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

/- Xor3
  x ^ y ^ z
  x + y + z - 2*x*y - 2*x*z - 2*y*z + 4*x*y*z
  x * (1 - 2*y - 2*z + 4*y*z ) + y + z - 2*y*z
which can be split into Circom format
yz = y*z
out = x * (1 - 2*y - 2*z + 4*yz) + y + z - 2 * yz
-/
def xor3 (x y z : F32 p) : ClapM p (F32 p) :=
  (x.zip (y.zip z)).mapM
    fun (x, y, z) => do
      let yz ← share (← y * z)
      let yzTimes4 ← yz * (← mkF 4)
      let yzTimes2 ← yz * (← mkF 2)
      let yTimes2 ← y * (← mkF 2)
      let zTimes2 ← z * (← mkF 2)
      let parenthesis ← (← (← (← mkF 1) - yTimes2) - zTimes2) + yzTimes4
      (← (← (← x * parenthesis) + y) + z) - yzTimes2

namespace xor3

/-- The ideal value of one `mapM` step, mirroring the circuit's own construction so the value
equality in `step_convertsM` closes by `rfl`. -/
private def f_spec (v : ZMod p × (ZMod p × ZMod p)) : ZMod p :=
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  let yz := y * z
  let yzTimes4 := yz * 4
  let yzTimes2 := yz * 2
  let yTimes2 := y * 2
  let zTimes2 := z * 2
  let parenthesis := (1 - yTimes2 - zTimes2) + yzTimes4
  (x * parenthesis + y + z) - yzTimes2

private lemma step_convertsM
  {state : ClapMState p} {t : F p × (F p × F p)} {t_val : ZMod p × (ZMod p × ZMod p)}
  (h : Converts FTriple.conversion state t t_val)
:
  ConvertsM F.conversion
    ((fun (x, y, z) => do
        let yz ← share (← y * z)
        let yzTimes4 ← yz * (← mkF 4)
        let yzTimes2 ← yz * (← mkF 2)
        let yTimes2 ← y * (← mkF 2)
        let zTimes2 ← z * (← mkF 2)
        let parenthesis ← (← (← (← mkF 1) - yTimes2) - zTimes2) + yzTimes4
        (← (← (← x * parenthesis) + y) + z) - yzTimes2) t)
    state (f_spec t_val) True
:= by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨av, bv, cv⟩ := t_val
  dsimp only
  have h_a := FTriple.converts_fst h
  have h_b := FTriple.converts_snd_fst h
  have h_c := FTriple.converts_snd_snd h
  step mkMul.convertsM h_b h_c as bc
  step share.convertsM h_bc as yz
  step mkF.convertsM as four
  step mkMul.convertsM h_yz h_four as yzTimes4
  -- `h_a`, `h_b`, `h_c` all stay live across most of this chain, and `step` reframes every live
  -- `Converts` hypothesis at every step (docs/proving-circuits.md's failure mode for long chains
  -- that consume the same hypothesis repeatedly, worked in Base64Len/base64UrlLookup.lean).
  -- Seal them periodically with `replace` so the proof term stays linear instead of doubling.
  replace h_a := h_a
  replace h_b := h_b
  replace h_c := h_c
  replace h_yzTimes4 := h_yzTimes4
  step mkF.convertsM as two1
  step mkMul.convertsM h_yz h_two1 as yzTimes2
  step mkF.convertsM as two2
  step mkMul.convertsM h_b h_two2 as yTimes2
  replace h_a := h_a
  replace h_c := h_c
  replace h_yzTimes4 := h_yzTimes4
  replace h_yzTimes2 := h_yzTimes2
  step mkF.convertsM as two3
  step mkMul.convertsM h_c h_two3 as zTimes2
  step mkF.convertsM as one
  step mkSub.convertsM h_one h_yTimes2 as sub1
  replace h_a := h_a
  replace h_b := h_b
  replace h_yzTimes4 := h_yzTimes4
  replace h_yzTimes2 := h_yzTimes2
  step mkSub.convertsM h_sub1 h_zTimes2 as sub2
  step mkAdd.convertsM h_sub2 h_yzTimes4 as parenthesis
  step mkMul.convertsM h_a h_parenthesis as prod
  replace h_b := h_b
  replace h_c := h_c
  replace h_yzTimes2 := h_yzTimes2
  step mkAdd.convertsM h_prod h_b as sum1
  step mkAdd.convertsM h_sum1 h_c as sum2
  apply convertsM_of_convertsM (mkSub.convertsM h_sum2 h_yzTimes2)
  . rfl
  . trivial

/-- The boolean truth table from the file header, restated as a field identity. -/
private lemma f_spec_eq_bool (xb yb zb : Bool) :
  f_spec ((if xb then 1 else 0 : ZMod p),
          ((if yb then 1 else 0 : ZMod p), (if zb then 1 else 0 : ZMod p)))
    = if xb ^^ yb ^^ zb then (1 : ZMod p) else 0
:= by cases xb <;> cases yb <;> cases zb <;> simp [f_spec] <;> ring

lemma convertsM {state : ClapMState p}
  {x y z : F32 p}
  -- Ideal values
  {x_val y_val z_val : Vector Bool 32}
  -- Conversion hypotheses
  (h_x : Converts FArray.conversion state x x_val)
  (h_y : Converts FArray.conversion state y y_val)
  (h_z : Converts FArray.conversion state z z_val)
  :
  ConvertsM FArray.conversion (xor3 x y z) state
    (Vector.ofFn fun i ↦ x_val[i] ^^ y_val[i] ^^ z_val[i])
    True
:= by
  unfold xor3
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
        ((Vector.ofFn fun i ↦ x_val[i] ^^ y_val[i] ^^ z_val[i]).map
          (fun b ↦ if b then (1 : ZMod p) else 0)).toList
      congr 1
      ext i hi
      simp [hvals_def, Vector.getElem_ofFn, f_spec_eq_bool])
    wellFormed := h_mapM.wellFormed
    constraints := h_mapM.constraints
  }

end xor3
