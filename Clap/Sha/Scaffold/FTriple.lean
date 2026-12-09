-- NOT NEEDED: SHA2 is going to be sourced from elsewhere, so this scaffold (and the gadgets
-- built on it: `ch`, `maj`, `xor3`) should not be ported here. Left in place for now, pending
-- removal.

import Clap.Model.Convert.Specialised

/-!
Element conversion for a zipped `(x, (y, z))` triple, as produced by
`(x.zip (y.zip z)).mapM f` over three same-length bit vectors. The nested pair `FPair.conversion`
(`Clap/Model/Convert/Specialised.lean`) cannot express this, since it is pinned to a flat
`F p × F p`. Shared by the SHA2 gadgets built this way (`Clap.Sha.ch`, `Clap.Sha.maj`, …).
-/

namespace Clap.Lang

variable {p : ℕ}

namespace FTriple

abbrev conversion : Conversion p (F p × (F p × F p)) where
  IdealT := ZMod p × (ZMod p × ZMod p)
  toExprs t := [t.1, t.2.1, t.2.2]
  conversion v := [v.1, v.2.1, v.2.2]

lemma converts_intro
  {state : ClapMState p} {x y z : F p} {xv yv zv : ZMod p}
  (h_x : Converts F.conversion state x xv)
  (h_y : Converts F.conversion state y yv)
  (h_z : Converts F.conversion state z zv)
:
  Converts conversion state (x, (y, z)) (xv, (yv, zv))
:= by
  obtain ⟨_, x_varSet, x_wf, x_val⟩ := h_x
  obtain ⟨_, y_varSet, y_wf, y_val⟩ := h_y
  obtain ⟨_, z_varSet, z_wf, z_val⟩ := h_z
  simp at x_varSet x_wf x_val y_varSet y_wf y_val z_varSet z_wf z_val
  refine ⟨by simp, ?_, ?_, ?_⟩ <;>
  · intro ⟨ib, h_ib⟩
    simp at h_ib ⊢
    interval_cases ib <;> simp [*]

lemma converts_fst
  {state : ClapMState p} {t : F p × (F p × F p)} {t_val : ZMod p × (ZMod p × ZMod p)}
  (h : Converts conversion state t t_val)
:
  Converts F.conversion state t.1 t_val.1
:= by
  have v0 := h.varSet_wf ⟨0, by simp⟩
  have w0 := h.expr_wf ⟨0, by simp⟩
  have a0 := h.value_eq ⟨0, by simp⟩
  simp [conversion] at v0 w0 a0
  exact ⟨by simp, fun _ ↦ by simpa using v0, fun _ ↦ by simpa using w0,
         fun _ ↦ by simpa using a0⟩

lemma converts_snd_fst
  {state : ClapMState p} {t : F p × (F p × F p)} {t_val : ZMod p × (ZMod p × ZMod p)}
  (h : Converts conversion state t t_val)
:
  Converts F.conversion state t.2.1 t_val.2.1
:= by
  have v1 := h.varSet_wf ⟨1, by simp⟩
  have w1 := h.expr_wf ⟨1, by simp⟩
  have a1 := h.value_eq ⟨1, by simp⟩
  simp [conversion] at v1 w1 a1
  exact ⟨by simp, fun _ ↦ by simpa using v1, fun _ ↦ by simpa using w1,
         fun _ ↦ by simpa using a1⟩

lemma converts_snd_snd
  {state : ClapMState p} {t : F p × (F p × F p)} {t_val : ZMod p × (ZMod p × ZMod p)}
  (h : Converts conversion state t t_val)
:
  Converts F.conversion state t.2.2 t_val.2.2
:= by
  have v2 := h.varSet_wf ⟨2, by simp⟩
  have w2 := h.expr_wf ⟨2, by simp⟩
  have a2 := h.value_eq ⟨2, by simp⟩
  simp [conversion] at v2 w2 a2
  exact ⟨by simp, fun _ ↦ by simpa using v2, fun _ ↦ by simpa using w2,
         fun _ ↦ by simpa using a2⟩

end FTriple

end Clap.Lang
