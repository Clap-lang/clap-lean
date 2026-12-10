import Clap.Asm.SHA256.Gadgets.addMod32
import Clap.Asm.SHA256.Gadgets.ch32
import Clap.Asm.SHA256.Gadgets.maj32
import Clap.Asm.SHA256.Gadgets.sigma
import Clap.Asm.SHA256.spec
import Clap.Model.Convert.Vector
import Clap.Lang.Data.FArray.normalized

namespace Clap.Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

def sha256Round (state : Vector (F32 p) 8) (k w : F32 p) : ClapM p (Vector (F32 p) 8) := do
  let a := state[0]
  let b := state[1]
  let c := state[2]
  let d := state[3]
  let e := state[4]
  let f := state[5]
  let g := state[6]
  let h := state[7]

  let sig1  ← upperSigma1 e
  let ch    ← ch32 e f g
  let sig0  ← upperSigma0 a
  let maj   ← maj32 a b c

  let new_e ← addMod32 3 #v[d, h, sig1, ch, k, w]
  let new_a ← addMod32 3 #v[h, sig1, ch, k, w, sig0, maj]

  return #v[new_a, a, b, c, new_e, e, f, g]

namespace sha256Round

omit [Fact p.Prime] [Fact (3 < p)] in
private lemma converts_vec8 {β : Type} {C : Conversion p β} {state : ClapMState p}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : β} {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : C.IdealT}
    (h₀ : Converts C state x₀ v₀) (h₁ : Converts C state x₁ v₁) (h₂ : Converts C state x₂ v₂)
    (h₃ : Converts C state x₃ v₃) (h₄ : Converts C state x₄ v₄) (h₅ : Converts C state x₅ v₅)
    (h₆ : Converts C state x₆ v₆) (h₇ : Converts C state x₇ v₇) :
    Converts (C.vector 8) state #v[x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] #v[v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] :=
  Conversion.vector.converts_of_forall fun i ↦ by fin_cases i <;> assumption

lemma spec_eq_sums (s : Vector (BitVec 32) 8) (k w : BitVec 32) :
    Spec.SHA256.sha256Round s k w =
      #v[(#v[s[7], Spec.SHA256.upperSigma1 s[4], Spec.SHA256.Ch s[4] s[5] s[6], k, w,
            Spec.SHA256.upperSigma0 s[0], Spec.SHA256.Maj s[0] s[1] s[2]]).sum,
         s[0], s[1], s[2],
         (#v[s[3], s[7], Spec.SHA256.upperSigma1 s[4], Spec.SHA256.Ch s[4] s[5] s[6], k, w]).sum,
         s[4], s[5], s[6]] := by
  rw [← Vector.sum_toList, ← Vector.sum_toList]
  simp only [Spec.SHA256.sha256Round, Vector.toList_mk, List.sum_cons, List.sum_nil, add_zero]
  congr 1
  ac_rfl

lemma spec_eq_sums_toBits (s : Vector (BitVec 32) 8) (k w : BitVec 32) :
    (Spec.SHA256.sha256Round s k w).map BitVec.toBits =
      #v[(#v[s[7], Spec.SHA256.upperSigma1 s[4], Spec.SHA256.Ch s[4] s[5] s[6], k, w,
            Spec.SHA256.upperSigma0 s[0], Spec.SHA256.Maj s[0] s[1] s[2]]).sum.toBits,
         s[0].toBits, s[1].toBits, s[2].toBits,
         (#v[s[3], s[7], Spec.SHA256.upperSigma1 s[4], Spec.SHA256.Ch s[4] s[5] s[6], k,
            w]).sum.toBits,
         s[4].toBits, s[5].toBits, s[6].toBits] := by
  rw [spec_eq_sums]
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]

lemma convertsM
  (h_p : 2 ^ 35 < p)
  {state : ClapMState p}
  {st : Vector (F32 p) 8}
  {st_val : Vector (BitVec 32) 8}
  {k w : F32 p}
  {k_val w_val : BitVec 32}
  (h₁ : ∀ i : Fin 8, FArray.NormalizedWithValues state st[i] st_val[i])
  (h₂ : FArray.NormalizedWithValues state k k_val)
  (h₃ : FArray.NormalizedWithValues state w w_val) :
  ConvertsM (FArray.conversion.vector 8) (sha256Round st k w) state
    ((Spec.SHA256.sha256Round st_val k_val w_val).map BitVec.toBits) True := by
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  rw [spec_eq_sums_toBits]
  have h_a := h₁ 0
  have h_b := h₁ 1
  have h_c := h₁ 2
  have h_d := h₁ 3
  have h_e := h₁ 4
  have h_f := h₁ 5
  have h_g := h₁ 6
  have h_h := h₁ 7
  dsimp only [FArray.NormalizedWithValues] at h_a h_b h_c h_d h_e h_f h_g h_h h₂ h₃
  unfold sha256Round
  dsimp only
  step upperSigma1.convertsM h_e as sig1
  step ch32.convertsM h_e h_f h_g as ch
  step upperSigma0.convertsM h_a as sig0
  step maj32.convertsM h_a h_b h_c as maj
  have h_new_e := addMod32.convertsM (cw := 3) (state := maj_state)
    (xs := #v[st[3], st[7], sig1_result, ch_result, k, w])
    (xs_val := #v[st_val[3], st_val[7], Spec.SHA256.upperSigma1 st_val[4],
      Spec.SHA256.Ch st_val[4] st_val[5] st_val[6], k_val, w_val])
    (by norm_num) (by omega)
    (by intro i; fin_cases i; exacts [h_d, h_h, h_sig1, h_ch, h₂, h₃])
  step h_new_e as new_e
  have h_new_a := addMod32.convertsM (cw := 3) (state := new_e_state)
    (xs := #v[st[7], sig1_result, ch_result, k, w, sig0_result, maj_result])
    (xs_val := #v[st_val[7], Spec.SHA256.upperSigma1 st_val[4],
      Spec.SHA256.Ch st_val[4] st_val[5] st_val[6], k_val, w_val, Spec.SHA256.upperSigma0 st_val[0],
      Spec.SHA256.Maj st_val[0] st_val[1] st_val[2]])
    (by norm_num) (by omega)
    (by intro i; fin_cases i; exacts [h_h, h_sig1, h_ch, h₂, h₃, h_sig0, h_maj])
  step h_new_a as new_a
  apply convertsM_pure
  · exact converts_vec8 h_new_a h_a h_b h_c h_new_e h_e h_f h_g
  · simp

end sha256Round

end Clap.Lang
