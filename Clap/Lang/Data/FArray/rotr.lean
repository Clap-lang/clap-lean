import Clap.Lang.Core.F.mkF

def Vector.rotr {α : Type} {w : ℕ} (v : Vector α w) (n : ℕ) : Vector α w :=
  Vector.ofFn fun i ↦ v[(i.val + n) % w]'(Nat.mod_lt _ i.pos)

@[simp]
lemma Vector.getElem_rotr {α : Type} {w n i : ℕ} {v : Vector α w} (hi : i < w) :
  (v.rotr n)[i] = v[(i + n) % w]'(Nat.mod_lt _ (by omega)) := by
  simp [Vector.rotr]

@[simp]
lemma BitVec.toBits_rotr {w : ℕ} {x : BitVec w} {n : ℕ} :
  x.toBits.rotr n = (x.rotateRight n).toBits := by
  ext i hi
  simp only [Vector.getElem_rotr, BitVec.getElem_toBits, BitVec.getElem_rotateRight]
  have hw : 0 < w := by omega
  have hr := Nat.mod_lt n hw
  split
  · congr 1
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
    omega
  · congr 1
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
    rw [show i + n % w = (i - (w - n % w)) + w by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

namespace Clap.Lang.FArray

variable {p : ℕ}

lemma converts_rotr
  {w n : ℕ}
  {state : ClapMState p}
  {exprs : FArray p w}
  {vals : Vector Bool w}
  (h : Converts conversion state exprs vals) :
  Converts conversion state (exprs.rotr n) (vals.rotr n) := by
  rewrite [converts_iff_FB_converts] at ⊢ h
  intro ⟨i, h_i⟩
  convert (h ⟨(i + n) % w, Nat.mod_lt _ (by omega)⟩) using 1 <;> simp

end Clap.Lang.FArray
