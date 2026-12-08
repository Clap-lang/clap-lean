import Clap.SoundComplete.Gates.Rows

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ} {σ σ' : HashConsSt p} {s s' : ℕ} {e o : ExprRef} {rows : Array ExprRef}

/-- The builder with rows `cs` is the builder with no rows, with `cs` put in front. -/
theorem isZero_eq_map (cs : Array ExprRef) :
    (ConstraintSystem.isZero cs s e : HashConsM p _) =
      (fun r ↦ (r.1, cs ++ r.2.1, r.2.2)) <$> ConstraintSystem.isZero #[] s e := by
  simp [ConstraintSystem.isZero, map_bind]

/-- isZero's rows on `inv = n`, `o = n + 1` for an input of value `ve`. -/
def isZeroVals (Γ : VarStore p) (n : ℕ) (ve : Option (ZMod p)) : List (Option (ZMod p)) :=
  [osub (osub (some 1) (omul Γ[n]? ve)) Γ[n + 1]?, omul Γ[n + 1]? ve]

/-- The values of isZero's rows and output from the value of its input. -/
theorem spec_isZero {Γ : VarStore p} (cs : Array ExprRef) (n : ℕ) {e : ExprRef}
    {ve : Option (ZMod p)} (σ : HashConsSt p) (he : HasVal Γ σ e ve) :
    MonotonicSpec (isZero cs n e) σ fun σ' res ↦ res.2.2 = n + 2 ∧ HasVal Γ σ' res.1 Γ[n + 1]? ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (isZeroVals Γ n ve) := by
  unfold isZero
  refine (spec_mkVar Γ n σ).bind fun σ₁ inv hx₁ hinv ↦ ?_
  refine (spec_mkVar Γ (n + 1) σ₁).bind fun σ₂ o hx₂ ho ↦ ?_
  refine (spec_mkConstant Γ 1 σ₂).bind fun σ₃ c hx₃ hc ↦ ?_
  refine (spec_mkMul (by heap_mono) (by heap_mono)).bind fun σ₄ m hx₄ hm ↦ ?_
  refine (spec_mkSub (by heap_mono) hm).bind fun σ₅ d hx₅ hd ↦ ?_
  refine (spec_mkSub hd (by heap_mono)).bind fun σ₆ c1 hx₆ hc1 ↦ ?_
  refine (spec_mkMul (by heap_mono) (by heap_mono)).bind fun σ₇ c2 hx₇ hc2 ↦ ?_
  exact .pure ⟨rfl, by heap_mono, #[c1, c2], rfl, .cons (by heap_mono) (.cons hc2 .nil)⟩

/-- isZero's rows read only the variables of its input and slots `n` and `n + 1`. -/
theorem spec_isZero_vars (cs : Array ExprRef) (n : ℕ) {e : ExprRef} {S : Set ℕ}
    (σ : HashConsSt p) (he : VarsIn σ e S) (hn : n ∈ S) (hn1 : n + 1 ∈ S) :
    MonotonicSpec (isZero cs n e) σ fun σ' res ↦
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold isZero
  refine (spec_mkVar_vars hn σ).bind fun σ₁ inv hx₁ hinv ↦ ?_
  refine (spec_mkVar_vars hn1 σ₁).bind fun σ₂ o hx₂ ho ↦ ?_
  refine (spec_mkConstant_vars (S := S) 1 σ₂).bind fun σ₃ c hx₃ hc ↦ ?_
  refine (spec_mkMul_vars (by heap_mono) (by heap_mono)).bind fun σ₄ m hx₄ hm ↦ ?_
  refine (spec_mkSub_vars (by heap_mono) hm).bind fun σ₅ d hx₅ hd ↦ ?_
  refine (spec_mkSub_vars hd (by heap_mono)).bind fun σ₆ c1 hx₆ hc1 ↦ ?_
  refine (spec_mkMul_vars (by heap_mono) (by heap_mono)).bind fun σ₇ c2 hx₇ hc2 ↦ ?_
  refine .pure ⟨#[c1, c2], rfl, fun c hc ↦ ?_⟩
  rcases (by simpa using hc : c = c1 ∨ c = c2) with rfl | rfl <;> heap_mono

/-- If the operand has value `val e` and the rows hold then slot `s + 1` holds whether it is 0. -/
theorem isZero_sound [Fact p.Prime]
    (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.isZero e) val rows := by
  intro hop hrows
  have he := hop e (by simp [WitnessGenerator.gateArgs])
  obtain ⟨-, -, -, new, hnew, hvals⟩ := (spec_isZero #[] s σ he).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  have h0 := (forall₂_zero_iff hvals).mp fun r hr ↦ hrows r (Array.mem_def.mpr hr)
  simp only [isZeroVals, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at h0
  obtain ⟨h1, h2⟩ := h0
  refine ⟨trivial, fun t ht ↦ ?_⟩
  obtain rfl : t = 0 := by simp [Gate.numAllocStep] at ht; omega
  simp only [outputOffset, stepOutputs, Nat.add_zero]
  rcases hi : Γ[s]? with _ | i <;> rcases ho : Γ[s + 1]? with _ | o' <;>
    simp [hi, ho] at h1 h2 ⊢
  split_ifs with hx
  · rw [hx] at h1
    linear_combination -h1
  · exact h2.resolve_right hx

/-- If the operand has value `val e` and the slots hold its inverse and flag then the rows hold. -/
theorem isZero_complete [Fact p.Prime]
    (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.isZero e) val rows := by
  intro hop _ hslots
  have he := hop e (by simp [WitnessGenerator.gateArgs])
  obtain ⟨-, -, -, new, hnew, hvals⟩ := (spec_isZero #[] s σ he).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  rw [gateWitness_isZero] at hslots
  have hi : Γ[s]? = some (val e)⁻¹ := by simpa using hslots 0 (by simp)
  have ho : Γ[s + 1]? = some (if val e = 0 then 1 else 0) := by simpa using hslots 1 (by simp)
  intro c hc
  refine (forall₂_zero_iff hvals).mpr ?_ c (Array.mem_def.mp hc)
  by_cases hx : val e = 0 <;> simp [isZeroVals, hi, ho, hx]

/-- isZero extends the heap and moves the counter by two, with no hypothesis. -/
theorem spec_isZero_numAlloc (cs : Array ExprRef) (n : ℕ) (e : ExprRef) (σ : HashConsSt p) :
    MonotonicSpec (isZero cs n e) σ fun _ res ↦ res.2.2 = n + 2 := by
  unfold isZero
  exact (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦ .pure rfl

/-- extends the heap and takes two slots, and its rows read the operand and them. -/
theorem isZero_valid (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.isZero e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.isZero e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.isZero e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.isZero e), x ∈ ⦃a, σ⦄.varSet) := by
  obtain ⟨hx, hs⟩ := (spec_isZero_numAlloc #[] s e σ).of_run hrun
  refine ⟨hx, hs, fun hrefs ↦ ?_⟩
  have he : VarsIn σ e (GateVars σ s (.isZero e)) := varsIn_operand
    (by simp [WitnessGenerator.gateArgs]) (hrefs e (by simp [WitnessGenerator.gateArgs]))
  obtain ⟨-, new, hnew, hrows⟩ := (spec_isZero_vars #[] s σ he
    (slot_mem_gateVars le_rfl (by simp [gateSlots, isZero.numAllocStep]))
    (slot_mem_gateVars (by omega) (by simp [gateSlots, isZero.numAllocStep]))).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  exact valid_of_varsIn hrows

/-- appends its rows to the rows it is given. -/
theorem isZero_frame (hrun : (ConstraintSystem.isZero #[] s e).run σ = ((o, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.isZero cs s e).run σ = ((o, cs ++ rows, s'), σ') := by
  rw [isZero_eq_map]
  simp only [HashConsM.run, StateT.run_map] at hrun ⊢
  rw [hrun]
  rfl

/-- From a cache that holds the operand's value, the witness generator writes the honest witness. -/
theorem isZero_witness [Fact p.Prime] {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.isZero e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.isZeroUnsafe cache trace e = trace ++ gateWitness (.isZero e) val := by
  simp only [WitnessGenerator.isZeroUnsafe, gateWitness_isZero,
    get!_of_getElem? (hc e (by simp [WitnessGenerator.gateArgs])), beq_iff_eq]
  rfl

end Clap.SoundComplete
