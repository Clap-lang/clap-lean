import Clap.SoundComplete.Gates.Rows

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ} {σ σ' : HashConsSt p} {s s' : ℕ} {e v : ExprRef} {rows : Array ExprRef}

/-- The builder with rows `cs` is the builder with no rows, with `cs` put in front. -/
theorem share_eq_map (cs : Array ExprRef) :
    (ConstraintSystem.share cs s e : HashConsM p _) =
      (fun r ↦ (r.1, cs ++ r.2.1, r.2.2)) <$> ConstraintSystem.share #[] s e := by
  simp only [ConstraintSystem.share, map_bind, map_pure, Array.push_eq_append,
    Array.empty_append]

/-- share's row on slot `n` for an input of value `ve`. -/
def shareVals (Γ : VarStore p) (n : ℕ) (ve : Option (ZMod p)) : List (Option (ZMod p)) :=
  [osub ve Γ[n]?]

/-- The value of share's row from the value of its input. -/
theorem spec_share {Γ : VarStore p} (cs : Array ExprRef) (n : ℕ) {e : ExprRef}
    {ve : Option (ZMod p)} (σ : HashConsSt p) (he : HasVal Γ σ e ve) :
    MonotonicSpec (share cs n e) σ fun σ' res ↦ res.2.2 = n + 1 ∧ HasVal Γ σ' res.1 Γ[n]? ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (shareVals Γ n ve) := by
  unfold share
  refine (spec_mkVar Γ n σ).bind fun σ₁ v hx₁ hv ↦ ?_
  refine (spec_mkSub (by heap_mono) hv).bind fun σ₂ c hx₂ hc ↦ ?_
  exact .pure ⟨rfl, by heap_mono, #[c], Array.push_eq_append, .cons hc .nil⟩

/-- share's row reads only the variables of its input and slot `n`. -/
theorem spec_share_vars (cs : Array ExprRef) (n : ℕ) {e : ExprRef} {S : Set ℕ}
    (σ : HashConsSt p) (he : VarsIn σ e S) (hn : n ∈ S) :
    MonotonicSpec (share cs n e) σ fun σ' res ↦
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold share
  refine (spec_mkVar_vars hn σ).bind fun σ₁ v hx₁ hv ↦ ?_
  refine (spec_mkSub_vars (by heap_mono) hv).bind fun σ₂ c hx₂ hc ↦ ?_
  refine .pure ⟨#[c], Array.push_eq_append, fun c' hc' ↦ ?_⟩
  rw [Array.mem_singleton] at hc'
  subst hc'
  exact hc

/-- If the operand has value `val e` and the row holds then slot `s` holds `val e`. -/
theorem share_sound (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.share e) val rows := by
  intro hop hrows
  have he := hop e (by simp [WitnessGenerator.gateArgs])
  obtain ⟨-, -, -, new, hnew, hvals⟩ := (spec_share #[] s σ he).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  have h0 := (forall₂_zero_iff hvals).mp fun r hr ↦ hrows r (Array.mem_def.mpr hr)
  obtain ⟨a, ha, hs⟩ := osub_eq_zero.mp (h0 _ (List.mem_singleton_self _))
  cases ha
  refine ⟨trivial, fun t ht ↦ ?_⟩
  obtain rfl : t = 0 := by simp [Gate.numAllocStep] at ht; omega
  simpa [outputOffset, stepOutputs] using hs

/-- If the operand has value `val e` and slot `s` holds it then the row holds. -/
theorem share_complete [Fact p.Prime]
    (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.share e) val rows := by
  intro hop _ hslots
  have he := hop e (by simp [WitnessGenerator.gateArgs])
  obtain ⟨-, -, -, new, hnew, hvals⟩ := (spec_share #[] s σ he).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  rw [gateWitness_share] at hslots
  have hs : Γ[s]? = some (val e) := by simpa using hslots 0 (by simp)
  intro c hc
  exact (forall₂_zero_iff hvals).mpr (by simp [shareVals, hs]) c (Array.mem_def.mp hc)

/-- extends the heap and takes one slot, and its row reads the operand and that slot. -/
theorem share_valid (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.share e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.share e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.share e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.share e), x ∈ ⦃a, σ⦄.varSet) := by
  have hext : MonotonicSpec (ConstraintSystem.share #[] s e) σ fun _ res ↦ res.2.2 = s + 1 := by
    unfold ConstraintSystem.share
    exact (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun _ _ _ _ ↦
      (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ .pure rfl
  obtain ⟨hx, hs⟩ := hext.of_run hrun
  refine ⟨hx, hs, fun hrefs ↦ ?_⟩
  have he : VarsIn σ e (GateVars σ s (.share e)) := varsIn_operand
    (by simp [WitnessGenerator.gateArgs]) (hrefs e (by simp [WitnessGenerator.gateArgs]))
  obtain ⟨-, new, hnew, hrows⟩ := (spec_share_vars #[] s σ he
    (slot_mem_gateVars le_rfl (by simp [gateSlots, share.numAllocStep]))).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  exact valid_of_varsIn hrows

/-- appends its row to the rows it is given. -/
theorem share_frame (hrun : (ConstraintSystem.share #[] s e).run σ = ((v, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.share cs s e).run σ = ((v, cs ++ rows, s'), σ') := by
  rw [share_eq_map]
  simp only [HashConsM.run, StateT.run_map] at hrun ⊢
  rw [hrun]
  rfl

/-- From a cache that holds the operand's value, the witness generator writes the honest witness. -/
theorem share_witness [Fact p.Prime] {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.share e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.share cache trace e = trace ++ gateWitness (.share e) val := by
  rw [gateWitness_share, WitnessGenerator.share,
    get!_of_getElem? (hc e (by simp [WitnessGenerator.gateArgs])), Array.push_eq_append]

end Clap.SoundComplete
