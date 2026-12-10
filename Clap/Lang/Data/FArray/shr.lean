import Clap.Lang.Core.F.mkF

def Vector.shr {α : Type} {w : ℕ} (v : Vector α w) (n : ℕ) (fill : α) : Vector α w :=
  Vector.ofFn fun i ↦ if h : i.val + n < w then v[i.val + n] else fill

@[simp]
lemma Vector.getElem_shr {α : Type} {w n i : ℕ} {v : Vector α w} {fill : α} (hi : i < w) :
  (v.shr n fill)[i] = if h : i + n < w then v[i + n] else fill := by
  simp [Vector.shr]

@[simp]
lemma BitVec.toBits_shr {w : ℕ} {x : BitVec w} {n : ℕ} :
  x.toBits.shr n false = (x >>> n).toBits := by
  ext i hi
  simp only [Vector.getElem_shr, BitVec.getElem_toBits, BitVec.getElem_ushiftRight]
  split
  · rw [Nat.add_comm n i, BitVec.getLsbD_eq_getElem (by omega)]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]

namespace Clap.Lang.FArray

variable {p : ℕ}

def shr {w : ℕ} (v : FArray p w) (n : ℕ) : ClapM p (FArray p w) := do
  let zeroRef ← mkF 0
  return Vector.shr v n zeroRef

namespace shr

lemma convertsM
  [p.AtLeastTwo]
  {w n : ℕ}
  {v : FArray p w}
  {vals : Vector Bool w}
  {state : ClapMState p}
  (h_v : Converts FArray.conversion state v vals) :
  ConvertsM FArray.conversion (shr v n) state (vals.shr n false) True := by
  unfold shr
  step mkF.convertsM as zeroRef
  apply convertsM_pure
  . rewrite [converts_iff_FB_converts] at ⊢ h_v
    intro ⟨i, h_i⟩
    simp only [Fin.getElem_fin, Vector.getElem_shr]
    split
    . exact h_v ⟨i + n, by omega⟩
    . exact FB.converts_zero h_zeroRef
  . trivial

end Clap.Lang.FArray.shr
