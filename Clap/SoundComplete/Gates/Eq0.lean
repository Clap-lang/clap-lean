import Clap.SoundComplete.Gates.Basic

namespace Clap.SoundComplete

variable {p : ℕ} [Fact p.Prime] {σ σ' : HashConsSt p} {s s' : ℕ} {e : ExprRef}
  {rows : Array ExprRef}

/-- If the operand has value `val e` and the row holds then `val e = 0`. -/
theorem eq0_sound (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.eq0 e) val rows := by
  sorry

/-- If the operand has value `val e = 0` then the row holds. -/
theorem eq0_complete (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.eq0 e) val rows := by
  sorry

/-- extends the heap and takes no slots, and its row reads only the operand. -/
theorem eq0_valid (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ')) :
    Ext σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.eq0 e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.eq0 e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.eq0 e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.eq0 e), x ∈ ⦃a, σ⦄.varSet) := by
  sorry

/-- appends its row to the rows it is given. -/
theorem eq0_frame (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ'))
    (cs : Array ExprRef) : (ConstraintSystem.eq0 cs s e).run σ = ((cs ++ rows, s'), σ') := by
  sorry

/-- The witness generator writes nothing for eq0. -/
theorem eq0_witness (cache : ValueCache p) (trace : Array (ZMod p)) (val : ExprRef → ZMod p) :
    WitnessGenerator.eq0 cache trace e = trace ++ gateWitness (.eq0 e) val := by
  rw [gateWitness_eq0, Array.append_empty]
  rfl

end Clap.SoundComplete
