import Clap.Compiler.Opt.UnionFind.Basic

/-!
# Repeated gates

The gate finder that merges a gate with an earlier gate it repeats.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace UnionFind

/-- Each gate with the kind, parameters and operand keys of an earlier gate has its wires. -/
def repeated : GateFinder p where
  readsIds := true
  State := Std.HashMap ((ℕ × List ℕ) × List ℕ) (ℕ × ℕ)
  init := {}
  step _ view seen :=
    if gateSlots view.gate == 0 || !forced (p := p) view.gate then (#[], seen) else
    match seen.getThenInsertIfNew? (shape view.gate, view.ids) (view.index, view.start) with
    | (some (first, other), seen) =>
      (foldRange 0 (gateSlots view.gate) #[] fun eqs i ↦
        eqs.push ⟨[(other + i, 1), (view.start + i, -1)], .repeated view.index first⟩, seen)
    | (none, seen) => (#[], seen)

end UnionFind

end Clap.Opt
