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

/-- The rule for `l ⋆ r` from the nodes of its operands. -/
def rule (op : BinaryOp) (a b : Option (CacheExpr p)) : Rule p :=
  match a, b with
  | some (.c x), some (.c y) => .const (apply op x y)
  | some (.c x), _ =>
    match op with
    | .add => if x = 0 then .right else .keep
    | .sub => .keep
    | .mul => if x = 0 then .const 0 else if x = 1 then .right else .keep
  | _, some (.c y) =>
    match op with
    | .add | .sub => if y = 0 then .left else .keep
    | .mul => if y = 0 then .const 0 else if y = 1 then .left else .keep
  | _, _ => .keep

/-- `l ⋆ r` in `heap`, where `l` and `r` are folded. -/
def foldBinary (heap : HashConsSt p) (l r : ExprRef) (op : BinaryOp) : ExprRef × HashConsSt p :=
  match rule op heap.exprs[l]? heap.exprs[r]? with
  | .const k => (HashConsM.mkConstant k).run heap
  | .left => (l, heap)
  | .right => (r, heap)
  | .keep => (HashConsM.saveExpr (.binary_op l r op)).run heap

/-- Folds the nodes `i, i + 1, …` of `σ` into `heap`. `refs` holds the folded ref of each earlier
node and `origins` the node of `σ` behind each node appended to `heap`. -/
def foldLoop (σ : HashConsSt p) (i : ℕ) (refs : Array ExprRef) (heap : HashConsSt p)
    (origins : Array ExprRef) : Array ExprRef × HashConsSt p × Array ExprRef :=
  if h : i < σ.exprs.size then
    match σ.exprs[i] with
    | .binary_op l r op =>
      let size := heap.size
      let (ref, heap) := foldBinary heap (refs[l]?.getD l) (refs[r]?.getD r) op
      foldLoop σ (i + 1) (refs.push ref) heap (if size < heap.size then origins.push i else origins)
    | _ => foldLoop σ (i + 1) (refs.push i) heap origins
  else (refs, heap, origins)
termination_by σ.exprs.size - i

/-- The folded ref of each node of `σ`, the heap with the folded nodes, and the node of `σ`
behind each appended node. -/
def foldHeap (σ : HashConsSt p) : Array ExprRef × HashConsSt p × Array ExprRef :=
  foldLoop σ 0 #[] σ #[]

/-- Each assertion on its folded node. A system with an assertion outside its heap is kept. -/
def run (cs : ConstraintSystem p) : ConstraintSystem p × Origin :=
  if cs.eq0s.all (· < cs.σ.size) then
    let (refs, heap, origins) := foldHeap cs.σ
    let size := cs.σ.size
    (⟨cs.eq0s.map (refs[·]?.getD 0), heap⟩,
      ⟨fun a ↦ a, fun r ↦ if r < size then r else origins[r - size]?.getD r⟩)
  else (cs, .id)

/-- For each heap node, whether an assertion reaches it. -/
def _root_.Clap.ConstraintSystem.live (cs : ConstraintSystem p) : Array Bool := Id.run do
  let n := cs.σ.size
  let mut live := Array.replicate n false
  for r in cs.eq0s do
    if r < n then live := live.set! r true
  for k in [0:n] do
    let i := n - 1 - k
    if live[i]! then
      if let some (.binary_op l r _) := cs.σ.exprs[i]? then
        live := (live.set! l true).set! r true
  return live

/-- No binary node that an assertion reaches folds further. -/
def isNormal (cs : ConstraintSystem p) : Bool :=
  let live := cs.live
  (List.range cs.σ.size).all fun i ↦
    !live[i]! || match cs.σ.exprs[i]? with
      | some (.binary_op l r op) => rule op cs.σ.exprs[l]? cs.σ.exprs[r]? == .keep
      | _ => true

end Cfold

def cfold : Pass p := ⟨"cfold", Cfold.run⟩

end Clap.Opt
