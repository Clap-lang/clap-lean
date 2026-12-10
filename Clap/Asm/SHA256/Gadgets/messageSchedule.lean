import Clap.Asm.SHA256.Gadgets.addMod32
import Clap.Asm.SHA256.Gadgets.sigma
import Clap.Asm.SHA256.spec
import Clap.Lang.Core.Combinators.foldlRange
import Clap.Model.Convert.Vector
import Clap.Lang.Data.FArray.normalized

namespace Clap.Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

def scheduleStep (w : Vector (F32 p) 64) (i : Fin 48) : ClapM p (Vector (F32 p) 64) := do
  let j := i.val + 16
  let s1 ← lowerSigma1 w[j - 2]
  let s0 ← lowerSigma0 w[j - 15]
  let wj ← addMod32 2 #v[s1, w[j - 7], s0, w[j - 16]]
  return w.set j wj

def messageSchedule (block : Vector (F32 p) 16) : ClapM p (Vector (F32 p) 64) := do
  let zero32 ← F32.default
  -- Placeholders
  let init := block ++ Vector.replicate 48 zero32
  foldlRange 48 init fun w i ↦ scheduleStep w i

variable {state : ClapMState p}

namespace scheduleStep

lemma convertsM
  {w : Vector (F32 p) 64}
  {w_val : Vector (BitVec 32) 64}
  {i : Fin 48}
  (h₁ : 2 ^ 35 < p)
  (h : Converts (FArray.conversion.vector 64) state w (w_val.map BitVec.toBits)) :
  ConvertsM (FArray.conversion.vector 64) (scheduleStep w i) state
    ((w_val.set (i.val + 16)
      ((Spec.SHA256.lowerSigma1 w_val[i.val + 16 - 2] + w_val[i.val + 16 - 7]) +
        (Spec.SHA256.lowerSigma0 w_val[i.val + 16 - 15] + w_val[i.val + 16 - 16]))).map
      BitVec.toBits) True := by
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  have h_word : ∀ j (hj : j < 64), FArray.NormalizedWithValues state w[j] w_val[j] :=
    fun j hj ↦ by simpa using FArray.converts_vector_getElem h hj
  have h₂ := h_word (i.val + 16 - 2) (by omega)
  have h₇ := h_word (i.val + 16 - 7) (by omega)
  have h₁₅ := h_word (i.val + 16 - 15) (by omega)
  have h₁₆ := h_word (i.val + 16 - 16) (by omega)
  dsimp only [FArray.NormalizedWithValues] at h₂ h₇ h₁₅ h₁₆
  unfold scheduleStep
  dsimp only
  step lowerSigma1.convertsM h₂ as s1
  step lowerSigma0.convertsM h₁₅ as s0
  have h_wj := addMod32.convertsM (cw := 2) (state := s0_state)
    (xs := #v[s1_result, w[i.val + 16 - 7], s0_result, w[i.val + 16 - 16]])
    (xs_val := #v[Spec.SHA256.lowerSigma1 w_val[i.val + 16 - 2], w_val[i.val + 16 - 7],
      Spec.SHA256.lowerSigma0 w_val[i.val + 16 - 15], w_val[i.val + 16 - 16]])
    (by norm_num) (by omega) (by intro j; fin_cases j; exacts [h_s1, h₇, h_s0, h₁₆])
  step h_wj as wj
  apply convertsM_pure
  · rw [Vector.map_set]
    convert FArray.converts_vector_set (i := i.val + 16) h h_wj (by omega) using 3
    rw [← Vector.sum_toList]
    simp only [Vector.toList_mk, List.sum_cons, List.sum_nil, add_zero]
    ac_rfl
  · simp

end scheduleStep

namespace messageSchedule

lemma convertsM
  {block : Vector (F32 p) 16}
  {block_val : Vector (BitVec 32) 16}
  (h₁ : 2 ^ 35 < p)
  (h₂ : ∀ i : Fin 16, FArray.NormalizedWithValues state block[i] block_val[i]) :
  ConvertsM
    (FArray.conversion.vector 64)
    (messageSchedule block)
    state
    ((Spec.SHA256.messageSchedule block_val).map BitVec.toBits)
    True := by
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  have h_zero := F32.default.convertsM (p := p) (state := state)
  have h_block' := fun i ↦ converts_skip h_zero (h₂ i)
  unfold messageSchedule Spec.SHA256.messageSchedule
  step h_zero as zero32
  dsimp only
  refine convertsM_of_convertsM (convertsM_foldlRange (C_acc := FArray.conversion.vector 64)
    (fun w ↦ w.map BitVec.toBits) (C_ctx := FUnit.conversion) (ctx := ()) (ctx_val := ())
    (body := fun w i ↦ scheduleStep w i)
    (spec := fun w (i : Fin 48) ↦ w.set (i.val + 16)
      ((Spec.SHA256.lowerSigma1 w[i.val + 16 - 2] + w[i.val + 16 - 7]) +
        (Spec.SHA256.lowerSigma0 w[i.val + 16 - 15] + w[i.val + 16 - 16])))
    (init_val := Vector.ofFn fun i ↦ if h : i.val < 16 then block_val[i.val] else 0)
    FUnit.converts ?_ (fun i {_} {_} {_} _ h_acc ↦ scheduleStep.convertsM h₁ h_acc)) rfl (by simp)
  apply Conversion.vector.converts_of_forall
  intro ⟨j, hj⟩
  rw [Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
  simp only
  by_cases h_lt : j < 16
  · rw [Vector.getElem_append_left h_lt, dif_pos h_lt]
    exact h_block' ⟨j, h_lt⟩
  · have h_bits : (0 : BitVec 32).toBits = Vector.replicate 32 false := by ext; simp
    rw [Vector.getElem_append_right (by omega) (by omega), dif_neg h_lt, h_bits,
      Vector.getElem_replicate]
    exact h_zero32

end messageSchedule

end Clap.Lang
