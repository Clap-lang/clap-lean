import Clap.Asm.SHA256.Gadgets.round
import Clap.Asm.SHA256.spec
import Clap.Model.Convert.Vector
import Clap.Lang.Data.FArray.normalized
import Clap.Lang.Data.FArray.ofBitVec
import Clap.Lang.Core.Combinators.foldlRange

namespace Clap.Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

def sha256Rounds (state : Vector (F32 p) 8) (w : Vector (F32 p) 64) :
  ClapM p (Vector (F32 p) 8)
:= do
  foldlRange 64 state fun v i ↦ do
    let k ← FArray.ofBitVec Spec.SHA256.K[i].toBitVec
    sha256Round v k w[i]

namespace sha256Rounds

variable {clapState : ClapMState p}

lemma convertsM
  (h_p : 2 ^ 35 < p)
  {st : Vector (F32 p) 8}
  {w : Vector (F32 p) 64}
  {st_val : Vector (BitVec 32) 8}
  {w_val : Vector (BitVec 32) 64}
  (h_st : ∀ i : Fin 8, FArray.NormalizedWithValues clapState st[i] st_val[i])
  (h_w : ∀ i : Fin 64, FArray.NormalizedWithValues clapState w[i] w_val[i])
  :
  ConvertsM (FArray.conversion.vector 8) (sha256Rounds st w) clapState
    ((Spec.SHA256.sha256Rounds st_val w_val).map BitVec.toBits)
    True
:= by
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  have h_w : Converts (FArray.conversion.vector 64) clapState w (w_val.map BitVec.toBits) :=
    Conversion.vector.converts_of_forall fun i ↦ by simpa [Vector.getElem_map] using h_w i
  have h_st : Converts (FArray.conversion.vector 8) clapState st (st_val.map BitVec.toBits) :=
    Conversion.vector.converts_of_forall fun i ↦ by simpa [Vector.getElem_map] using h_st i
  refine convertsM_of_convertsM
    (convertsM_foldlRange (C_acc := FArray.conversion.vector 8) (fun v ↦ v.map BitVec.toBits)
      (C_ctx := FArray.conversion.vector 64) (ctx := w) (ctx_val := w_val.map BitVec.toBits)
      (init := st) (init_val := st_val)
      (body := fun v i ↦ do
        let k ← FArray.ofBitVec (Spec.SHA256.K[i]).toBitVec
        sha256Round v k w[i])
      (spec := fun v i ↦ Spec.SHA256.sha256Round v (Spec.SHA256.K[i]).toBitVec w_val[i])
      h_w h_st
      ?_) rfl (by simp)
  clear h_w h_st
  intro i state' acc acc_val h_ctx h_acc
  have h_word : FArray.NormalizedWithValues state' w[i] w_val[i] := by
    have h := FArray.converts_vector_getElem h_ctx i.isLt
    simpa [Fin.getElem_fin, Vector.getElem_map] using h
  dsimp only [FArray.NormalizedWithValues] at h_word
  step (FArray.ofBitVec.convertsM (p := p)) as k
  have h_k' : FArray.NormalizedWithValues k_state k_result (Spec.SHA256.K[i]).toBitVec := h_k
  have h_acc_forall' : ∀ j : Fin 8, FArray.NormalizedWithValues k_state acc[j] acc_val[j] :=
    fun j ↦ by
      have h := FArray.converts_vector_getElem h_acc j.isLt
      simpa [Fin.getElem_fin, Vector.getElem_map] using h
  exact convertsM_of_convertsM (sha256Round.convertsM h_p h_acc_forall' h_k' h_word) rfl (by simp)


end sha256Rounds
