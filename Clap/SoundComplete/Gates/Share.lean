import Clap.SoundComplete.Gates.Basic

namespace Clap.SoundComplete

variable {p : ℕ} [Fact p.Prime] {σ σ' : HashConsSt p} {s s' : ℕ} {e v : ExprRef}
  {rows : Array ExprRef}

/-- If the operand has value `val e` and the row holds then slot `s` holds `val e`. -/
theorem share_sound (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.share e) val rows := by
  sorry

/-- If the operand has value `val e` and slot `s` holds it then the row holds. -/
theorem share_complete (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.share e) val rows := by
  sorry

/-- extends the heap and takes one slot, and its row reads the operand and that slot. -/
theorem share_valid (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ')) :
    Ext σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.share e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.share e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.share e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.share e), x ∈ ⦃a, σ⦄.varSet) := by
  sorry

/-- appends its row to the rows it is given. -/
theorem share_frame (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.share cs s e).run σ = ((v, cs ++ rows, s'), σ') := by
  sorry

/-- From a cache that holds the operand's value, the witness generator writes the honest witness. -/
theorem share_witness {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.share e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.share cache trace e = trace ++ gateWitness (.share e) val := by
  rw [gateWitness_share, WitnessGenerator.share,
    get!_of_getElem? (hc e (by simp [WitnessGenerator.gateArgs])), Array.push_eq_append]

end Clap.SoundComplete
