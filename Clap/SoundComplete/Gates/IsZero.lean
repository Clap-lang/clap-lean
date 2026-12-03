import Clap.SoundComplete.Gates.Basic

namespace Clap.SoundComplete

variable {p : ℕ} [Fact p.Prime] {σ σ' : HashConsSt p} {s s' : ℕ} {e o : ExprRef}
  {rows : Array ExprRef}

/-- If the operand has value `val e` and the rows hold then slot `s + 1` holds whether it is 0. -/
theorem isZero_sound (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.isZero e) val rows := by
  sorry

/-- If the operand has value `val e` and the slots hold its inverse and flag then the rows hold. -/
theorem isZero_complete (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.isZero e) val rows := by
  sorry

/-- extends the heap and takes two slots, and its rows read the operand and them. -/
theorem isZero_valid (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ')) :
    Ext σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.isZero e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.isZero e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.isZero e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.isZero e), x ∈ ⦃a, σ⦄.varSet) := by
  sorry

/--  appends its rows to the rows it is given. -/
theorem isZero_frame (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.isZero cs s e).run σ = ((o, cs ++ rows, s'), σ') := by
  sorry

/-- From a cache that holds the operand's value, the witness generator writes the honest witness. -/
theorem isZero_witness {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.isZero e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.isZeroUnsafe cache trace e = trace ++ gateWitness (.isZero e) val := by
  simp only [WitnessGenerator.isZeroUnsafe, gateWitness_isZero,
    get!_of_getElem? (hc e (by simp [WitnessGenerator.gateArgs])), beq_iff_eq]
  rfl

end Clap.SoundComplete
