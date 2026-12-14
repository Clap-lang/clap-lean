import Clap.Model.ConstraintSystem.toCs
import Clap.Compiler.Loops

/-!
# Constant folding

`cfold` computes every operation on two constants and removes the identities `e + 0`, `0 + e`,
`e - 0`, `e * 1`, `1 * e`, `e * 0` and `0 * e`.
-/

namespace Clap.Opt.Cfold

variable {p : ℕ} [Fact (Nat.Prime p)]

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

/-- The rule for `l ⋆ r` from the nodes of its operands. A product with `0` is that operand. -/
def rule (op : BinaryOp) (a b : Option (CacheExpr p)) : Rule p :=
  match a, b, op with
  | some (.c x), some (.c y), _ => .const (apply op x y)
  | some (.c x), _, .add => if x.val == 0 then .right else .keep
  | some (.c x), _, .mul => if x.val == 0 then .left else if x.val == 1 then .right else .keep
  | _, some (.c y), .add | _, some (.c y), .sub => if y.val == 0 then .left else .keep
  | _, some (.c y), .mul => if y.val == 0 then .right else if y.val == 1 then .left else .keep
  | _, _, _ => .keep

/-- The folded ref of each node of `σ`, the heap with the folded nodes, and the node of `σ` behind
each appended node. A node whose operands did not change keeps its ref. -/
def foldHeap (σ : HashConsSt p) : Array ExprRef × HashConsSt p × Array ExprRef :=
  foldIdx σ.exprs (.emptyWithCapacity σ.size, σ, #[]) fun (refs, heap, origins) e i ↦
    match e with
    | .binary_op l r op =>
      let l' := refs.getD l l
      let r' := refs.getD r r
      let size := heap.size
      let (ref, heap) := match rule op heap.exprs[l']? heap.exprs[r']? with
        | .const k => (HashConsM.mkConstant k).run heap
        | .left => (l', heap)
        | .right => (r', heap)
        | .keep =>
          if l' == l && r' == r then (i, heap)
          else (HashConsM.saveExpr (.binary_op l' r' op)).run heap
      (refs.push ref, heap, if size < heap.size then origins.push i else origins)
    | _ => (refs.push i, heap, origins)

/-- Each assertion on its folded node, and the input node behind each node. A system with an
assertion outside its heap is kept. -/
def run (cs : ConstraintSystem p) : ConstraintSystem p × (ExprRef → ExprRef) :=
  let size := cs.σ.size
  if foldIdx cs.eq0s true fun inside r _ ↦ inside && r < size then
    let (refs, heap, origins) := foldHeap cs.σ
    (⟨mapLoop cs.eq0s (refs[·]?.getD 0), heap⟩,
      fun r ↦ if r < size then r else origins[r - size]?.getD r)
  else (cs, fun r ↦ r)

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
  foldIdx cs.σ.exprs true fun normal e i ↦
    normal && match live[i]?.getD false, e with
      | true, .binary_op l r op => rule op cs.σ.exprs[l]? cs.σ.exprs[r]? == .keep
      | _, _ => true

end Clap.Opt.Cfold
