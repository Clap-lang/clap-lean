import Clap.SoundComplete.FpMul.Arith
import Clap.Model.WitnessGenerator.fpMul

/-! The values of the honest fpmul block. -/

namespace Clap.SoundComplete

open Polynomial

variable {p : ℕ}

/-! ### CompPoly coefficients -/

/-- A fold of `C vᵢ·Xⁱ` over `l` has as coefficient `j` the sum of the `vᵢ` with `i = j`. -/
theorem coeff_foldr_toCompPoly [Fact p.Prime] {k : ℕ} (v : Vector (ZMod p) k) (j : ℕ) :
    ∀ l : List (Fin k), (l.foldr (fun (i : Fin k) poly ↦ poly + CompPoly.CPolynomial.C v[i] *
      CompPoly.CPolynomial.X ^ (i : ℕ)) 0).coeff j =
        (l.map fun i : Fin k ↦ if j = (i : ℕ) then v[i] else 0).sum
  | [] => CompPoly.CPolynomial.coeff_zero j
  | i :: l => by
    rw [List.foldr_cons, CompPoly.CPolynomial.coeff_add, coeff_foldr_toCompPoly v j l,
      CompPoly.CPolynomial.C_mul_X_pow_eq_monomial, CompPoly.CPolynomial.coeff_monomial,
      List.map_cons, List.sum_cons, add_comm]

/-- `toCompPoly v` has the coefficients of `vpoly v`. -/
theorem coeff_toCompPoly [Fact p.Prime] {k : ℕ} (v : Vector (ZMod p) k) (j : ℕ) :
    (WitnessGenerator.toCompPoly v).coeff j = (vpoly fun i : Fin k ↦ v[i]).coeff j := by
  rw [WitnessGenerator.toCompPoly, coeff_foldr_toCompPoly, ← Fin.sum_univ_def]
  simp only [vpoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- Polynomials with the same coefficients have products with the same coefficients. -/
theorem coeff_mul_of_coeff_eq {P P' : CompPoly.CPolynomial (ZMod p)} {Q Q' : (ZMod p)[X]}
    (h : ∀ j, P.coeff j = Q.coeff j) (h' : ∀ j, P'.coeff j = Q'.coeff j) (j : ℕ) :
    (P * P').coeff j = (Q * Q').coeff j := by
  rw [CompPoly.CPolynomial.coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h, h']

/-- Polynomials with the same coefficients have differences with the same coefficients. -/
theorem coeff_sub_of_coeff_eq {P P' : CompPoly.CPolynomial (ZMod p)} {Q Q' : (ZMod p)[X]}
    (h : ∀ j, P.coeff j = Q.coeff j) (h' : ∀ j, P'.coeff j = Q'.coeff j) (j : ℕ) :
    (P - P').coeff j = (Q - Q').coeff j := by
  rw [CompPoly.CPolynomial.coeff_sub, coeff_sub, h, h']

/-- The first `2k - 1` coefficients of the product of two `toCompPoly`s are those of
`vpoly a * vpoly b`. -/
theorem vpoly_toCompPoly_mul [Fact p.Prime] {k : ℕ} (a b : Vector (ZMod p) k) :
    vpoly (fun j : Fin (2 * k - 1) ↦
      (WitnessGenerator.toCompPoly a * WitnessGenerator.toCompPoly b).coeff j) =
      vpoly (fun i : Fin k ↦ a[i]) * vpoly fun i : Fin k ↦ b[i] := by
  ext j
  rw [coeff_vpoly]
  split_ifs with hj
  · exact coeff_mul_of_coeff_eq (coeff_toCompPoly a) (coeff_toCompPoly b) j
  · exact (coeff_eq_zero_of_degree_lt ((degree_mul_vpoly_lt _ _).trans_le
      (by exact_mod_cast Nat.not_lt.mp hj))).symm

/-- The first `2k - 1` coefficients of the honest `t` are those of
`vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r`. -/
theorem vpoly_toCompPoly_rows [Fact p.Prime] {k : ℕ} (a b p' q r : Vector (ZMod p) k) :
    vpoly (fun j : Fin (2 * k - 1) ↦
      (WitnessGenerator.toCompPoly a * WitnessGenerator.toCompPoly b -
        WitnessGenerator.toCompPoly p' * WitnessGenerator.toCompPoly q -
          WitnessGenerator.toCompPoly r).coeff j) =
      vpoly (fun i : Fin k ↦ a[i]) * vpoly (fun i : Fin k ↦ b[i]) -
        vpoly (fun i : Fin k ↦ p'[i]) * vpoly (fun i : Fin k ↦ q[i]) -
          vpoly fun i : Fin k ↦ r[i] := by
  ext j
  rw [coeff_vpoly]
  split_ifs with hj
  · exact coeff_sub_of_coeff_eq (coeff_sub_of_coeff_eq
      (coeff_mul_of_coeff_eq (coeff_toCompPoly a) (coeff_toCompPoly b))
      (coeff_mul_of_coeff_eq (coeff_toCompPoly p') (coeff_toCompPoly q))) (coeff_toCompPoly r) j
  · exact (coeff_eq_zero_of_degree_lt ((degree_rows_lt _ _ _ _ _).trans_le
      (by exact_mod_cast Nat.not_lt.mp hj))).symm

/-! ### The honest carry list -/

/-- Each honest carry times `2 ^ w` is its limb plus the carry before it, or plus `c` for the first
one. -/
theorem mul_carry_getD [Fact p.Prime] {w : ℕ} (h2 : (2 : ZMod p) ^ w ≠ 0) :
    ∀ (ls : List (ZMod p)) (c : ZMod p) (i : ℕ), i + 1 < ls.length →
      2 ^ w * (WitnessGenerator.carry w ls c).getD i 0 =
        ls.getD i 0 + if i = 0 then c else (WitnessGenerator.carry w ls c).getD (i - 1) 0
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | l :: l' :: rest, c, 0, _ => by
    simp only [WitnessGenerator.carry, List.getD_cons_zero]
    exact mul_div_cancel₀ _ h2
  | l :: l' :: rest, c, i + 1, h => by
    have ih := mul_carry_getD h2 (l' :: rest) ((l + c) / 2 ^ w) i (by simp at h ⊢; omega)
    simp only [WitnessGenerator.carry, List.getD_cons_succ] at ih ⊢
    rw [ih]
    congr 1
    rcases i with _ | i
    · simp
    · simp

/-- The honest carries of `t` satisfy the carry rows. -/
theorem carry_heq [Fact p.Prime] {w n : ℕ} (h2 : (2 : ZMod p) ^ w ≠ 0) (t c : ℕ → ZMod p)
    (hc : ∀ i, c i = (WitnessGenerator.carry w ((List.range n).map t) 0).getD i 0) :
    ∀ i < n - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i := by
  intro i hi
  have h := mul_carry_getD h2 ((List.range n).map t) 0 i (by simp; omega)
  have hl : ((List.range n).map t).getD i 0 = t i := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_range (show i < n by omega)]
  rw [hl] at h
  rw [hc i, h]
  split_ifs with hi0
  · simp
  · rw [hc (i - 1)]

/-- The honest carries of the rows' polynomial `t` satisfy the carry rows, their range checks and
the overflow row. -/
theorem honest_carries [Fact p.Prime] {w k : ℕ}
    (hp : 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p) (hk : 0 < k)
    (a b p' q r : Fin k → ZMod p) (ha : ∀ i, (a i).val < 2 ^ w) (hb : ∀ i, (b i).val < 2 ^ w)
    (hp' : ∀ i, (p' i).val < 2 ^ w) (hq : ∀ i, (q i).val < 2 ^ w) (hr : ∀ i, (r i).val < 2 ^ w)
    (hdiv : limbsSum w a * limbsSum w b = limbsSum w p' * limbsSum w q + limbsSum w r)
    (t : ℕ → ZMod p)
    (ht : vpoly (fun j : Fin (2 * k - 1) ↦ t j) =
      vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r)
    (c : ℕ → ZMod p)
    (hc : ∀ i, c i = (WitnessGenerator.carry w ((List.range (2 * k - 1)).map t) 0).getD i 0) :
    (∀ i < 2 * k - 1 - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i) ∧
      (∀ i < 2 * k - 1 - 1, (c i + ((2 * k - 1 : ℕ) : ZMod p) * 2 ^ (w + 1)).val <
        2 ^ (w + Nat.clog 2 (2 * k - 1) + 2)) ∧
      t (2 * k - 1 - 1) + (if 2 * k - 1 = 1 then 0 else c (2 * k - 1 - 2)) = 0 := by
  have h2 := zmod_two_pow_ne_zero (p := p) (w := w) ((Nat.pow_lt_pow_right (by norm_num)
    (show w < 2 * w + Nat.clog 2 (2 * k - 1) + 4 by omega)).trans_le hp)
  have heq := carry_heq h2 t c hc
  exact ⟨heq, carry_rows_of_divMod hp hk a b p' q r ha hb hp' hq hr hdiv t c ht heq⟩

end Clap.SoundComplete
