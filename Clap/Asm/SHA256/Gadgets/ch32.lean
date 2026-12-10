import Clap.Asm.rows
import Clap.Lang.Core.Combinators.ofFnM
import Clap.Lang.Core.FB.ch
import Clap.Lang.Data.Widths
import Clap.Asm.SHA256.spec
import Clap.Lang.Data.FArray.normalized

namespace Clap.Lang

variable {p : ℕ}

def ch32 (e f g : F32 p) : ClapM p (F32 p) :=
  Vector.ofFnM fun i ↦ FB.ch e[i] f[i] g[i]

namespace ch32

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {e f g : F32 p}
  {e_val f_val g_val : BitVec 32}
  (h₁ : FArray.NormalizedWithValues state e e_val)
  (h₂ : FArray.NormalizedWithValues state f f_val)
  (h₃ : FArray.NormalizedWithValues state g g_val) :
  ConvertsM FArray.conversion (ch32 e f g) state (Spec.SHA256.Ch e_val f_val g_val).toBits True := by
  unfold ch32 BitVec.toBits Spec.SHA256.Ch
  apply FArray.convertsM_ofFnM (FArray.converts_append (FArray.converts_append h₁ h₂) h₃)
  intro i state' h
  obtain ⟨he, hf, hg⟩ := getElem_append₃ (a := e) (b := f) (c := g) i.isLt
  obtain ⟨hev, hfv, hgv⟩ := getElem_append₃ (a := e_val.toBits) (b := f_val.toBits)
    (c := g_val.toBits) i.isLt
  have h_e' := FArray.converts_getElem h (i := i) (by omega)
  have h_f' := FArray.converts_getElem h (i := 32 + i) (by omega)
  have h_g' := FArray.converts_getElem h (i := 32 + 32 + i) (by omega)
  rw [he, hev] at h_e'
  rw [hf, hfv] at h_f'
  rw [hg, hgv] at h_g'
  simp only [BitVec.getElem_toBits] at h_e' h_f' h_g'
  simpa [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not] using
    FB.ch.convertsM h_e' h_f' h_g'

end ch32

end Clap.Lang
