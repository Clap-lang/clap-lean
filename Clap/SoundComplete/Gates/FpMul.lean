import Clap.SoundComplete.FpMul.Complete

namespace Clap.SoundComplete

open EvalSt (FpmulHolds stepOutputs)

variable {p : ℕ} {σ σ' : HashConsSt p} {s s' w k : ℕ}
  {a b p' r : Vector ExprRef k} {rows : Array ExprRef}

/-- If the limbs have values `val` and the rows hold then fpmul's step holds and the output slots
hold the limbs of `a·b mod p'`, vacuously when the field bound fails and every row is `1`. -/
theorem fpMul_sound [Fact p.Prime]
    (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateSound Γ σ σ' s (.fpmul w k a b p') val rows := by
  intro hop hrows
  have hlimb : ∀ (v : Vector ExprRef k), (∀ e ∈ v, e ∈ Gate.args
      (.fpmul w k a b p')) → ∀ i : Fin k, HasVal Γ σ v[i] (some (v.map val)[i]) := fun v hv i ↦ by
    simpa using hop _ (hv _ (Vector.getElem_mem _))
  have ha := hlimb a fun e he ↦ by simp [Gate.args, he]
  have hb := hlimb b fun e he ↦ by simp [Gate.args, he]
  have hp := hlimb p' fun e he ↦ by simp [Gate.args, he]
  obtain ⟨-, -, new, hnew, hvals⟩ := (spec_fpMul (Γ := Γ) #[] s w k a b p' σ ha hb hp).of_run hrun
  have h0 := (rowsHold_iff_of_vals hnew hvals).mp hrows
  split_ifs at h0 with hw
  · obtain ⟨hc, hout⟩ := fpMulVals_sound hw h0
    refine ⟨hc, fun t ht ↦ ?_⟩
    simp only [Gate.numAllocStep] at ht
    have := hout t ht
    simp only [ConstraintSystem.outputOffset, stepOutputs,
      ConstraintSystem.num2bits.numAllocStep]
    convert this using 2
    all_goals first | rfl | ring
  · exfalso
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (fpMulVals_ne_nil Γ s w k _ _ _)
    have := h0 _ (List.mem_map_of_mem hv)
    simp at this

/-- If the limbs have values `val`, fpmul's step holds and the slots hold the honest witness then
the rows hold. -/
theorem fpMul_complete [Fact p.Prime]
    (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateComplete Γ σ σ' s (.fpmul w k a b p') val rows := by
  intro hop hstep hslots
  have hF : FpmulHolds w k (a.map val) (b.map val) (p'.map val) := hstep
  have hlimb : ∀ (v : Vector ExprRef k), (∀ e ∈ v, e ∈ Gate.args
      (.fpmul w k a b p')) → ∀ i : Fin k, HasVal Γ σ v[i] (some (v.map val)[i]) := fun v hv i ↦ by
    simpa using hop _ (hv _ (Vector.getElem_mem _))
  have ha := hlimb a fun e he ↦ by simp [Gate.args, he]
  have hb := hlimb b fun e he ↦ by simp [Gate.args, he]
  have hp := hlimb p' fun e he ↦ by simp [Gate.args, he]
  obtain ⟨-, -, new, hnew, hvals⟩ := (spec_fpMul (Γ := Γ) #[] s w k a b p' σ ha hb hp).of_run hrun
  rw [if_pos hF.2.2.2.2.2] at hvals
  rw [gateWitness_fpmul_block] at hslots
  exact (rowsHold_iff_of_vals hnew hvals).mpr (fpMulVals_complete hF hslots)

/-- extends the heap and takes its slots, and its rows read the limbs and the slots. -/
theorem fpMul_valid (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ')) :
    GateValid σ σ' s s' (.fpmul w k a b p') rows := by
  obtain ⟨hx, -⟩ := spec_fpMul_ext.of_run hrun
  have hs : s' = s + ConstraintSystem.fpMul.numAllocStep w k := by
    have h := ConstraintSystem.fpMul.numAllocStep_eq (constraints := #[]) (numAlloc := s)
      (width := w) (k := k) (a := a) (b := b) (p' := p') (σ := σ)
    rw [HashConsM.getResult, hrun] at h
    exact h
  refine ⟨hx, by simpa [ConstraintSystem.gateSlots] using hs, fun hrefs ↦ ?_⟩
  have hlimb : ∀ v : Vector ExprRef k,
      (∀ e ∈ v, e ∈ Gate.args (.fpmul w k a b p')) →
        ∀ i : Fin k, VarsIn σ v[i] (GateVars σ s (.fpmul w k a b p')) := fun v hv i ↦
    varsIn_operand (hv _ (Vector.getElem_mem _)) (hrefs _ (hv _ (Vector.getElem_mem _)))
  obtain ⟨-, new, hnew, hrows⟩ := (spec_fpMul_vars #[] s w k a b p' σ
    (hlimb a fun e he ↦ by simp [Gate.args, he])
    (hlimb b fun e he ↦ by simp [Gate.args, he])
    (hlimb p' fun e he ↦ by simp [Gate.args, he])
    fun i hi ↦ slot_mem_gateVars (by omega)
      (by simp only [ConstraintSystem.gateSlots]; omega)).of_run hrun
  exact valid_of_varsIn hnew hrows

/-- appends its rows to the rows it is given. -/
theorem fpMul_frame (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.fpMul cs s w k a b p').run σ = ((r, cs ++ rows, s'), σ') :=
  frame_of_eq_map (m := (ConstraintSystem.fpMul · s w k a b p')) fpMul_eq_map hrun cs

/-- From a cache that holds the limbs' values, the witness generator writes the honest witness. -/
theorem fpMul_witness [Fact p.Prime] {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ Gate.args (.fpmul w k a b p'), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.fpMulUnsafe cache trace w a b p' =
      trace ++ gateWitness (.fpmul w k a b p') val := by
  rw [fpMulUnsafe_append, fpMulUnsafe_slices, gateWitness_fpmul_block,
    map_read (v := a) fun e he ↦ hc e (by simp [Gate.args, he]),
    map_read (v := b) fun e he ↦ hc e (by simp [Gate.args, he]),
    map_read (v := p') fun e he ↦ hc e (by simp [Gate.args, he])]

end Clap.SoundComplete
