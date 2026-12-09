-- NOT NEEDED: SHA2 is going to be sourced from elsewhere, so this gadget should not be ported
-- here. Left in place for now, pending removal.

import Clap.Lang.Data.Widths
import Clap.Lang.Core.Combinators.mapM
import Clap.Lang.Core.F.mkAdd
import Clap.Lang.Core.F.mkSub
import Clap.Lang.Core.F.mkMul
import Clap.Lang.Gate.share
import Clap.Sha.Scaffold.FTriple


open Clap Lang FArray Primes

variable {p : ℕ}

/-
Maj(x, y, z) =
  (x && y) XOR (x && z) XOR (y && z)
   x&y ^ x&z ^ y&z
   x*y + x*z + y*z - 2*x*y*z
   x*(y + z - 2*y*z) + y*z
which can be split into Circom format
yz = y*z
out = x*(y + z - 2*yz) + yz
-/
def maj (x y z : F32 p) : ClapM p (F32 p) :=
  (x.zip (y.zip z)).mapM
    fun (x, y, z) => do
      let yz ← share (← y * z)
      let yzTimes2 ← (← mkF 2) * yz
      let leftTerm ← share (← x * (← y + (← z - yzTimes2)))
      mkAdd leftTerm yz

namespace maj

/-- The ideal value of one `mapM` step: `x*(y+z-2*yz)+yz` as plain field arithmetic. -/
private def f_spec (v : ZMod p × (ZMod p × ZMod p)) : ZMod p :=
  v.1 * (v.2.1 + v.2.2 - 2 * (v.2.1 * v.2.2)) + v.2.1 * v.2.2

private lemma step_convertsM
  {state : ClapMState p} {t : F p × (F p × F p)} {t_val : ZMod p × (ZMod p × ZMod p)}
  (h : Converts FTriple.conversion state t t_val)
:
  ConvertsM F.conversion
    ((fun (x, y, z) => do
        let yz ← share (← y * z)
        let yzTimes2 ← (← mkF 2) * yz
        let leftTerm ← share (← x * (← y + (← z - yzTimes2)))
        mkAdd leftTerm yz) t)
    state (f_spec t_val) True
:= by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨av, bv, cv⟩ := t_val
  dsimp only
  have h_a := FTriple.converts_fst h
  have h_b := FTriple.converts_snd_fst h
  have h_c := FTriple.converts_snd_snd h
  step mkMul.convertsM h_b h_c as yz0
  step share.convertsM h_yz0 as yz
  step mkF.convertsM as two
  step mkMul.convertsM h_two h_yz as yzTimes2
  step mkSub.convertsM h_c h_yzTimes2 as sub
  step mkAdd.convertsM h_b h_sub as sum
  step mkMul.convertsM h_a h_sum as prod
  step share.convertsM h_prod as leftTerm
  apply convertsM_of_convertsM (mkAdd.convertsM h_leftTerm h_yz)
  . simp only [f_spec]; ring
  . trivial

/-- The boolean truth table from the file header, restated as a field identity. -/
private lemma f_spec_eq_bool (xb yb zb : Bool) :
  f_spec ((if xb then 1 else 0 : ZMod p),
          ((if yb then 1 else 0 : ZMod p), (if zb then 1 else 0 : ZMod p)))
    = if (xb && yb) ^^ (xb && zb) ^^ (yb && zb) then (1 : ZMod p) else 0
:= by
  cases xb <;> cases yb <;> cases zb <;> simp [f_spec]
  ring

lemma convertsM {state : ClapMState p}
  {x y z : F32 p}
  -- Ideal values
  {x_val y_val z_val : Vector Bool 32}
  -- Conversion hypotheses
  (h_x : Converts FArray.conversion state x x_val)
  (h_y : Converts FArray.conversion state y y_val)
  (h_z : Converts FArray.conversion state z z_val)
  :
  ConvertsM FArray.conversion (maj x y z) state
    (Vector.ofFn fun i ↦
      (x_val[i] && y_val[i]) ^^ (x_val[i] && z_val[i]) ^^ (y_val[i] && z_val[i])
    )
    True
:= by
  unfold maj
  set vals : Vector (ZMod p × (ZMod p × ZMod p)) 32 :=
    Vector.ofFn (fun i ↦ ((if x_val[i] then 1 else 0 : ZMod p),
                          ((if y_val[i] then 1 else 0 : ZMod p),
                           (if z_val[i] then 1 else 0 : ZMod p)))) with hvals_def
  have h_elems : ∀ i : Fin 32, Converts FTriple.conversion state (x.zip (y.zip z))[i] vals[i] := by
    intro i
    have hx := F.converts_of_FB_converts (FArray.converts_iff_FB_converts.mp h_x i)
    have hy := F.converts_of_FB_converts (FArray.converts_iff_FB_converts.mp h_y i)
    have hz := F.converts_of_FB_converts (FArray.converts_iff_FB_converts.mp h_z i)
    simpa [hvals_def, Vector.getElem_zip, Vector.getElem_ofFn] using
      FTriple.converts_intro hx hy hz
  have h_mapM := convertsM_mapM (C_elem := FTriple.conversion) (f_spec := f_spec) h_elems
    (fun h => step_convertsM h)
  exact {
    result := converts_cast h_mapM.result rfl (by
      show (vals.map f_spec).toList =
        ((Vector.ofFn fun i ↦
          (x_val[i] && y_val[i]) ^^ (x_val[i] && z_val[i]) ^^ (y_val[i] && z_val[i])).map
          (fun b ↦ if b then (1 : ZMod p) else 0)).toList
      congr 1
      ext i hi
      simp [hvals_def, Vector.getElem_ofFn, f_spec_eq_bool])
    wellFormed := h_mapM.wellFormed
    constraints := h_mapM.constraints
  }

end maj
