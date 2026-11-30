import Clap.Compiler.Opt.Pass

/-!
# Constant folding

`cfold` computes every operation on two constants and removes the identities `e + 0`, `0 + e`,
`e - 0`, `e * 1`, `1 * e`, `e * 0` and `0 * e`.
-/

namespace Clap.Opt

variable {p : ℕ}

namespace Cfold

/-- The value of `x ⋆ y`. -/
def apply : BinaryOp → ZMod p → ZMod p → ZMod p
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- What `l ⋆ r` folds to. -/
inductive Rule (p : ℕ) where
  | const (k : ZMod p)
  | left
  | right
  | keep
  deriving DecidableEq

/-- The rule for `l ⋆ r` from the nodes of its operands, where `zero` is 0 and `one` is 1. -/
def rule (op : BinaryOp) (a b : Option (CacheExpr p)) (zero one : ZMod p) : Rule p :=
  match a, b with
  | some (.c x), some (.c y) => .const (apply op x y)
  | some (.c x), _ =>
    match op with
    | .add => if x = zero then .right else .keep
    | .sub => .keep
    | .mul => if x = zero then .const zero else if x = one then .right else .keep
  | _, some (.c y) =>
    match op with
    | .add | .sub => if y = zero then .left else .keep
    | .mul => if y = zero then .const zero else if y = one then .left else .keep
  | _, _ => .keep

/-- `l ⋆ r` in `heap`, where `l` and `r` are folded and `existing` is its known ref, if any. -/
def foldBinary (heap : HashConsSt p) (existing : Option ExprRef) (l r : ExprRef) (op : BinaryOp) (zero one : ZMod p) : ExprRef × HashConsSt p :=
  match rule op heap.exprs[l]? heap.exprs[r]? zero one with
  | .const k => (HashConsM.mkConstant k).run heap
  | .left => (l, heap)
  | .right => (r, heap)
  | .keep => match existing with
    | some ref => (ref, heap)
    | none => (HashConsM.saveExpr (.binary_op l r op)).run heap

/-- The folded ref of each node of `σ`, the heap with the folded nodes, and the node of `σ` behind each appended node. -/
def foldHeap (σ : HashConsSt p) : Array ExprRef × HashConsSt p × Array ExprRef :=
  let distinct := σ.distinct
  let zero : ZMod p := 0
  let one : ZMod p := 1
  foldIdx σ.exprs (.emptyWithCapacity σ.size, σ, #[]) fun (refs, heap, origins) e i ↦
    match e with
    | .binary_op l r op =>
      let l' := refs.getD l l
      let r' := refs.getD r r
      let size := heap.size
      let existing := if distinct && l' == l && r' == r then some i else none
      let (ref, heap) := foldBinary heap existing l' r' op zero one
      (refs.push ref, heap, if size < heap.size then origins.push i else origins)
    | _ => (refs.push i, heap, origins)

/-- Each assertion on its folded node. A system with an assertion outside its heap is kept. -/
def run (cs : ConstraintSystem p) : ConstraintSystem p × Origin :=
  let size := cs.σ.size
  if foldIdx cs.eq0s true fun inside r _ ↦ inside && r < size then
    let (refs, heap, origins) := foldHeap cs.σ
    (⟨mapLoop cs.eq0s (refs[·]?.getD 0), heap⟩, ⟨fun a ↦ a, fun r ↦ if r < size then r else origins[r - size]?.getD r⟩)
  else (cs, .id)

/-- For each heap node, whether an assertion reaches it. -/
def _root_.Clap.ConstraintSystem.live (cs : ConstraintSystem p) : Array Bool :=
  let n := cs.σ.size
  let live := foldIdx cs.eq0s (Array.replicate n false) fun live r _ ↦ live.setIfInBounds r true
  foldRange 0 n live fun live k ↦
    let i := n - 1 - k
    match live[i]?.getD false, cs.σ.exprs[i]? with
    | true, some (.binary_op l r _) => (live.setIfInBounds l true).setIfInBounds r true
    | _, _ => live

/-- No binary node that an assertion reaches folds further. -/
def isNormal (cs : ConstraintSystem p) : Bool :=
  let live := cs.live
  let zero : ZMod p := 0
  let one : ZMod p := 1
  foldIdx cs.σ.exprs true fun normal e i ↦
    normal && match live[i]?.getD false, e with
      | true, .binary_op l r op => rule op cs.σ.exprs[l]? cs.σ.exprs[r]? zero one == .keep
      | _, _ => true

end Cfold

def cfold : Pass p := { name := "cfold", run := Cfold.run, keepsWires := true }

end Clap.Opt
