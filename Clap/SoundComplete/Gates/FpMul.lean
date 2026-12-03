import Clap.SoundComplete.Gates.Basic

namespace Clap.SoundComplete

variable {p : ℕ} [Fact p.Prime] {σ σ' : HashConsSt p} {s s' w k : ℕ}
  {a b p' r : Vector ExprRef k} {rows : Array ExprRef}

/-- If the limbs have values `val` and the rows hold then fpmul's step holds and the output slots
hold the limbs of `a·b mod p'`, vacuously when the field bound fails and every row is `1`. -/
theorem fpMul_sound (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateSound Γ σ σ' s (.fpmul w k a b p') val rows := by
  sorry

/-- If the limbs have values `val`, fpmul's step holds and the block is honest then the rows
hold. -/
theorem fpMul_complete
    (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateComplete Γ σ σ' s (.fpmul w k a b p') val rows := by
  sorry

/-- The builder extends the heap and takes its block, and its rows read the limbs and the block. -/
theorem fpMul_valid (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ')) :
    Ext σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.fpmul w k a b p') ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.fpmul w k a b p')) ∨
            ∃ e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), x ∈ ⦃e, σ⦄.varSet) := by
  sorry

/-- The builder appends its rows to the rows it is given. -/
theorem fpMul_frame (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.fpMul cs s w k a b p').run σ = ((r, cs ++ rows, s'), σ') := by
  sorry

end Clap.SoundComplete
