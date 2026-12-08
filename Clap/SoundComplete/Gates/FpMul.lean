import Clap.SoundComplete.FpMul.Complete

namespace Clap.SoundComplete

variable {p : ℕ} {σ σ' : HashConsSt p} {s s' w k : ℕ}
  {a b p' r : Vector ExprRef k} {rows : Array ExprRef}

/-- If the limbs have values `val` and the rows hold then fpmul's step holds and the output slots
hold the limbs of `a·b mod p'`, vacuously when the field bound fails and every row is `1`. -/
theorem fpMul_sound [Fact p.Prime]
    (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateSound Γ σ σ' s (.fpmul w k a b p') val rows := by
  intro hop hrows
  have hlimb : ∀ (v : Vector ExprRef k), (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs
      (.fpmul w k a b p')) → ∀ i : Fin k, HasVal Γ σ v[i] (some (v.map val)[i]) := fun v hv i ↦ by
    simpa using hop _ (hv _ (Vector.getElem_mem _))
  have ha := hlimb a fun e he ↦ by simp [WitnessGenerator.gateArgs, he]
  have hb := hlimb b fun e he ↦ by simp [WitnessGenerator.gateArgs, he]
  have hp := hlimb p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]
  obtain ⟨-, -, new, hnew, hvals⟩ := (spec_fpMul (Γ := Γ) #[] s w k a b p' σ ha hb hp).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  have h0 := (forall₂_zero_iff hvals).mp fun r hr ↦ hrows r (Array.mem_def.mpr hr)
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
  have hlimb : ∀ (v : Vector ExprRef k), (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs
      (.fpmul w k a b p')) → ∀ i : Fin k, HasVal Γ σ v[i] (some (v.map val)[i]) := fun v hv i ↦ by
    simpa using hop _ (hv _ (Vector.getElem_mem _))
  have ha := hlimb a fun e he ↦ by simp [WitnessGenerator.gateArgs, he]
  have hb := hlimb b fun e he ↦ by simp [WitnessGenerator.gateArgs, he]
  have hp := hlimb p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]
  obtain ⟨-, -, new, hnew, hvals⟩ := (spec_fpMul (Γ := Γ) #[] s w k a b p' σ ha hb hp).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  rw [if_pos hF.2.2.2.2.2] at hvals
  rw [gateWitness_fpmul_block] at hslots
  intro c hc
  exact (forall₂_zero_iff hvals).mpr (fpMulVals_complete hF hslots) c (Array.mem_def.mp hc)

/-- extends the heap and takes its slots, and its rows read the limbs and the slots. -/
theorem fpMul_valid (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.fpmul w k a b p') ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.fpmul w k a b p')) ∨
            ∃ e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), x ∈ ⦃e, σ⦄.varSet) := by
  obtain ⟨hx, -⟩ := (MonotonicSpec.of_wellFormed wellFormed_fpMul).of_run hrun
  have hs : s' = s + ConstraintSystem.fpMul.numAllocStep w k := by
    have h := ConstraintSystem.fpMul.numAllocStep_eq (constraints := #[]) (numAlloc := s)
      (width := w) (k := k) (a := a) (b := b) (p' := p') (σ := σ)
    rw [HashConsM.getResult, hrun] at h
    exact h
  refine ⟨hx, by simpa [ConstraintSystem.gateSlots] using hs, fun hrefs ↦ ?_⟩
  have hlimb : ∀ v : Vector ExprRef k,
      (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p')) →
        ∀ i : Fin k, VarsIn σ v[i] (GateVars σ s (.fpmul w k a b p')) := fun v hv i ↦
    varsIn_operand (hv _ (Vector.getElem_mem _)) (hrefs _ (hv _ (Vector.getElem_mem _)))
  obtain ⟨-, new, hnew, hrows⟩ := (spec_fpMul_vars #[] s w k a b p' σ
    (hlimb a fun e he ↦ by simp [WitnessGenerator.gateArgs, he])
    (hlimb b fun e he ↦ by simp [WitnessGenerator.gateArgs, he])
    (hlimb p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he])
    fun i hi ↦ slot_mem_gateVars (by omega)
      (by simp only [ConstraintSystem.gateSlots]; omega)).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  exact valid_of_varsIn hrows

/-- appends its rows to the rows it is given. -/
theorem fpMul_frame (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.fpMul cs s w k a b p').run σ = ((r, cs ++ rows, s'), σ') := by
  rw [fpMul_eq_map]
  simp only [HashConsM.run, StateT.run_map] at hrun ⊢
  rw [hrun]
  rfl

/-- From a cache that holds the limbs' values, the witness generator writes the honest witness. -/
theorem fpMul_witness [Fact p.Prime] {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.fpMulUnsafe cache trace w a b p' =
      trace ++ gateWitness (.fpmul w k a b p') val := by
  have h := fpMulUnsafe_congr (cache' := valCache val (argsEnd (.fpmul w k a b p'))) #[] w a b p'
    fun e he ↦ by
      rw [get!_of_getElem? (hc e he), get!_of_getElem? (getElem?_valCache_argsEnd he)]
  rw [fpMulUnsafe_append, h, gateWitness, WitnessGenerator.gateWitness]

end Clap.SoundComplete
