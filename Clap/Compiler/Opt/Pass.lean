import Clap.Model.ConstraintSystem.toCs

/-!
# Optimization passes

A pass rewrites a constraint system before lowering.
-/

namespace Clap

namespace Opt

variable {p : ℕ}

/-- Where the pieces of a pass's output come from. -/
structure Origin where
  /-- the input assertion behind each output assertion -/
  assertion : ℕ → ℕ
  /-- the input node behind each output node -/
  node : ExprRef → ExprRef

namespace Origin

def id : Origin := ⟨fun a ↦ a, fun r ↦ r⟩

/-- `first`, then `second`, back to the input of `first`. -/
def andThen (first second : Origin) : Origin :=
  ⟨first.assertion ∘ second.assertion, first.node ∘ second.node⟩

end Origin

/-- An optimization pass over constraint systems. -/
structure Pass (p : ℕ) where
  name : String
  run : ConstraintSystem p → ConstraintSystem p × Origin

/-- The passes in order. -/
def runPasses : List (Pass p) → ConstraintSystem p → ConstraintSystem p × Origin
  | [], cs => (cs, .id)
  | pass :: rest, cs =>
    let (cs₁, origin₁) := pass.run cs
    let (cs₂, origin₂) := runPasses rest cs₁
    (cs₂, origin₁.andThen origin₂)

end Opt

end Clap
