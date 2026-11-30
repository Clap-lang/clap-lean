import Clap.Compiler.Opt.Poly
import Clap.Compiler.Opt.UnionFind.Basic

/-!
# Gate keys

The keys of heap nodes under the replacements so far. Equal keys mean equal values.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace UnionFind

/-- A heap node under the replacements so far. -/
inductive NodeKey (p : ℕ) where
  | form (f : Coefficients p)
  | poly (f : Poly p)
  | binary (op : BinaryOp) (l r : ℕ)
  deriving BEq, Hashable

/-- Keys of the heap nodes walked so far. -/
structure Keys (p : ℕ) where
  /-- the linear form of each node, if it has one -/
  forms : Array (Option (Coefficients p)) := #[]
  /-- the polynomial of each node without a linear form, if it has one, when operands compare by polynomial -/
  polys : Array (Option (Poly p)) := #[]
  /-- the first node with the same key as each node -/
  ids : Array ℕ := #[]
  index : Std.HashMap (NodeKey p) ℕ := {}

/-- The linear form of `l ⋆ r` from the forms of its operands. -/
def combine (op : BinaryOp) (a b : Option (Coefficients p)) : Option (Coefficients p) :=
  match op, a, b with
  | .add, some x, some y => some (canonical (x ++ y))
  | .sub, some x, some y =>
    let _ : Neg (ZMod p) := inferInstance
    some (canonical (x ++ y.map fun (i, c) ↦ (i, -c)))
  | .mul, some x, some y => mulLinear? x y
  | .mul, some x, none => if isZeroForm x then some [] else none
  | .mul, none, some y => if isZeroForm y then some [] else none
  | _, _, _ => none

/-- `keys` with node `r` of `σ` added, and `θ` with the wires it reads resolved. `one` is 1. -/
def walkNode (config : Config) (σ : HashConsSt p) (one : ZMod p) (acc : Keys p × Subst p)
    (r : ℕ) : Keys p × Subst p :=
  let (⟨forms, polys, ids, index⟩, θ) := acc
  let byPoly := config.operands == .poly
  let byForm := byPoly || config.operands == .linear
  let (form, poly, nodeKey, θ) :
      Option (Coefficients p) × Option (Poly p) × NodeKey p × Subst p :=
    match σ.exprs[r]? with
    | some (.c k) => let f := if k.val == 0 then [] else [(0, k)]; (some f, none, .form f, θ)
    | some (.v s) =>
      let θ := θ.find (s + 1)
      let f := (θ.forms[s + 1]?.join).getD [(s + 1, one)]
      (some f, none, .form f, θ)
    | some (.binary_op l r' op) =>
      let la := forms[l]?.join
      let lb := forms[r']?.join
      let form := (combine op la lb).filter (·.length ≤ config.maxTerms)
      let poly := if byPoly && form.isNone then
          combinePoly config.polyTerms op la lb (polys[l]?.join) (polys[r']?.join)
        else none
      let key : NodeKey p := match (if byForm then form else none), poly with
        | some f, _ => .form f
        | none, some g => .poly g
        | none, none => .binary op (ids[l]?.getD l) (ids[r']?.getD r')
      (form, poly, key, θ)
    | none => (none, none, .binary .add r r, θ)
  let (first, index) := index.getThenInsertIfNew? nodeKey r
  (⟨forms.push form, if byPoly then polys.push poly else polys, ids.push (first.getD r), index⟩, θ)

end UnionFind

end Clap.Opt
