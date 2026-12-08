import Clap.SoundComplete.Gates.Rows

namespace Clap.SoundComplete

variable {p : ℕ} {σ σ' : HashConsSt p} {s s' : ℕ} {e : ExprRef} {rows : Array ExprRef}

/-- The builder pushes its operand as its row and keeps the counter and the heap. -/
theorem eq0_run (cs : Array ExprRef) :
    (ConstraintSystem.eq0 cs s e).run σ = ((cs.push e, s), σ) :=
  rfl

/-- Run from no rows, the builder's one row is its operand. -/
theorem eq0_of_run (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ')) :
    rows = #[e] ∧ s' = s ∧ σ' = σ := by
  rw [eq0_run] at hrun
  simp only [Prod.mk.injEq] at hrun
  exact ⟨hrun.1.1.symm, hrun.1.2.symm, hrun.2.symm⟩

/-- If the operand has value `val e` and the row holds then `val e = 0`. -/
theorem eq0_sound (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.eq0 e) val rows := by
  obtain ⟨rfl, rfl, rfl⟩ := eq0_of_run hrun
  intro hop hrows
  have he := (hop e (by simp [WitnessGenerator.gateArgs])).2
  rw [hrows e (by simp)] at he
  exact ⟨(Option.some_inj.mp he).symm, fun t ht ↦ absurd ht (by simp [Gate.numAllocStep])⟩

/-- If the operand has value `val e = 0` then the row holds. -/
theorem eq0_complete [Fact p.Prime]
    (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.eq0 e) val rows := by
  obtain ⟨rfl, rfl, rfl⟩ := eq0_of_run hrun
  intro hop hc _ c hc'
  obtain rfl : c = e := by simpa using hc'
  rw [(hop c (by simp [WitnessGenerator.gateArgs])).2]
  exact congrArg some hc

/-- extends the heap and takes no slots, and its row reads only the operand. -/
theorem eq0_valid (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.eq0 e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.eq0 e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.eq0 e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.eq0 e), x ∈ ⦃a, σ⦄.varSet) := by
  obtain ⟨rfl, rfl, rfl⟩ := eq0_of_run hrun
  refine ⟨MonotonicExt.refl _, rfl, fun hrefs ↦ valid_of_varsIn fun c hc ↦ ?_⟩
  obtain rfl : c = e := by simpa using hc
  exact varsIn_operand (by simp [WitnessGenerator.gateArgs])
    (hrefs c (by simp [WitnessGenerator.gateArgs]))

/-- appends its row to the rows it is given. -/
theorem eq0_frame (hrun : (ConstraintSystem.eq0 #[] s e).run σ = ((rows, s'), σ'))
    (cs : Array ExprRef) : (ConstraintSystem.eq0 cs s e).run σ = ((cs ++ rows, s'), σ') := by
  obtain ⟨rfl, rfl, rfl⟩ := eq0_of_run hrun
  rw [eq0_run, Array.push_eq_append]

/-- The witness generator writes nothing for eq0. -/
theorem eq0_witness [Fact p.Prime] {cache : ValueCache p} {val : ExprRef → ZMod p}
    (_hc : ∀ x ∈ WitnessGenerator.gateArgs (.eq0 e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.eq0 cache trace e = trace ++ gateWitness (.eq0 e) val := by
  rw [gateWitness_eq0, Array.append_empty]
  rfl

end Clap.SoundComplete
