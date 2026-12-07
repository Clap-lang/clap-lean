import Clap.SoundComplete.Gates.Basic

namespace Clap.SoundComplete

variable {p : ℕ} [Fact p.Prime] {σ σ' : HashConsSt p} {s s' w : ℕ} {e : ExprRef}
  {bits rows : Array ExprRef}

/-- If the operand has value `val e` and the rows hold then `val e < 2 ^ w ≤ p` and the slots from
`s` hold its bits, which holds vacuously when `2 ^ w > p` gives the false row `1`. -/
theorem num2bits_sound
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.num2bits w e) val rows := by
  sorry

/-- If the operand has value `val e < 2 ^ w ≤ p` and the slots from `s` hold its bits then the rows
hold. -/
theorem num2bits_complete
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.num2bits w e) val rows := by
  sorry

/-- extends the heap and takes `w` slots, and its rows read the operand and them. -/
theorem num2bits_valid
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.num2bits w e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.num2bits w e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.num2bits w e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.num2bits w e), x ∈ ⦃a, σ⦄.varSet) := by
  sorry

/--  appends its rows to the rows it is given. -/
theorem num2bits_frame
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.num2bits cs s w e).run σ = ((bits, cs ++ rows, s'), σ') := by
  sorry

/-- From a cache that holds the operand's value, the witness generator writes the honest witness. -/
theorem num2bits_witness {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.num2bits w e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.num2bitsUnsafe cache trace w e = trace ++ gateWitness (.num2bits w e) val := by
  simp only [WitnessGenerator.num2bitsUnsafe, gateWitness_num2bits,
    get!_of_getElem? (hc e (by simp [WitnessGenerator.gateArgs]))]

end Clap.SoundComplete
