import Mathlib.LinearAlgebra.Lagrange
import Clap.Util.Wheels

/-! The integer arithmetic behind fpmul's rows. -/

namespace Clap.SoundComplete

open Polynomial

variable {p : ℕ}

/-! ### Limbs -/

/-- The number that limbs of `w` bits stand for, on a function. -/
abbrev limbsSum (w : ℕ) {k : ℕ} (v : Fin k → ZMod p) : ℕ :=
  ∑ i : Fin k, (v i).val * (2 ^ w) ^ i.val

/-- The low limb plus `2 ^ w` times the number of the other limbs. -/
theorem limbsSum_succ (w : ℕ) {k : ℕ} (v : Fin (k + 1) → ZMod p) :
    limbsSum w v = (v 0).val + 2 ^ w * limbsSum w (fun i ↦ v i.succ) := by
  simp only [limbsSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The number of the lower limbs plus the top limb times `(2 ^ w) ^ k`. -/
theorem limbsSum_castSucc (w : ℕ) {k : ℕ} (v : Fin (k + 1) → ZMod p) :
    limbsSum w v = limbsSum w (fun i ↦ v i.castSucc) + (v (Fin.last k)).val * (2 ^ w) ^ k := by
  simp only [limbsSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- Limbs below `2 ^ w` stand for a number below `(2 ^ w) ^ k`. -/
theorem limbsSum_lt {w : ℕ} : ∀ {k : ℕ} (v : Fin k → ZMod p), (∀ i, (v i).val < 2 ^ w) →
    limbsSum w v < (2 ^ w) ^ k
  | 0, _, _ => by simp [limbsSum]
  | k + 1, v, hv => by
    have ih := limbsSum_lt (fun i ↦ v i.succ) fun i ↦ hv i.succ
    have h0 := hv 0
    have hmul : 2 ^ w * (limbsSum w (fun i ↦ v i.succ) + 1) ≤ 2 ^ w * (2 ^ w) ^ k :=
      Nat.mul_le_mul_left _ ih
    rw [limbsSum_succ, pow_succ, mul_comm ((2 ^ w) ^ k)]
    rw [mul_add, mul_one] at hmul
    omega

/-- Limbs below `2 ^ w` are the list of limbs of the number they stand for. -/
theorem natToLimbs_limbsSum [NeZero p] {w : ℕ} : ∀ {k : ℕ} (v : Fin k → ZMod p),
    (∀ i, (v i).val < 2 ^ w) → natToLimbs w k (limbsSum w v) = List.ofFn v
  | 0, _, _ => rfl
  | k + 1, v, hv => by
    rw [limbsSum_succ, List.ofFn_succ, natToLimbs, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hv 0), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hv 0), zero_add, ZMod.natCast_zmod_val,
      natToLimbs_limbsSum _ fun i ↦ hv i.succ]

/-- Limbs below `2 ^ w` are the vector of limbs of the number they stand for. -/
theorem natToLimbsV_limbsSum [NeZero p] {w k : ℕ} (r : Fin k → ZMod p)
    (hr : ∀ i, (r i).val < 2 ^ w) : ∀ i : Fin k, (natToLimbsV p w k (limbsSum w r))[i] = r i := by
  intro i
  simp [natToLimbsV, natToLimbs_limbsSum r hr]

/-- The limbs of a number below `(2 ^ w) ^ k` are below `2 ^ w` and stand for it when
`2 ^ w ≤ p`. -/
theorem natToLimbsV_spec {w : ℕ} (hw : 2 ^ w ≤ p) : ∀ {k n : ℕ}, n < (2 ^ w) ^ k →
    (∀ i : Fin k, (natToLimbsV p w k n)[i].val < 2 ^ w) ∧
      limbsSum w (fun i : Fin k ↦ (natToLimbsV p w k n)[i]) = n
  | 0, n, h => by
    refine ⟨fun i ↦ i.elim0, ?_⟩
    simp only [pow_zero, Nat.lt_one_iff] at h
    simp [limbsSum, h]
  | k + 1, n, h => by
    have hpos : 0 < 2 ^ w := by positivity
    have hd : n / 2 ^ w < (2 ^ w) ^ k :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← pow_succ]; exact h)
    obtain ⟨ih1, ih2⟩ := natToLimbsV_spec hw hd
    have h0 : (natToLimbsV p w (k + 1) n)[(0 : Fin (k + 1))] = ((n % 2 ^ w : ℕ) : ZMod p) := rfl
    have hs : ∀ i : Fin k,
        (natToLimbsV p w (k + 1) n)[i.succ] = (natToLimbsV p w k (n / 2 ^ w))[i] := fun i ↦ rfl
    have hv0 : ((n % 2 ^ w : ℕ) : ZMod p).val = n % 2 ^ w :=
      ZMod.val_natCast_of_lt ((Nat.mod_lt _ hpos).trans_le hw)
    refine ⟨fun i ↦ ?_, ?_⟩
    · induction i using Fin.cases with
      | zero =>
        rw [h0, hv0]
        exact Nat.mod_lt _ hpos
      | succ i =>
        rw [hs]
        exact ih1 i
    · rw [limbsSum_succ]
      simp only [h0, hs, hv0, ih2]
      exact Nat.mod_add_div n (2 ^ w)

/-- A limb `x` below `2 ^ w` with `x - y + 2 ^ w - 1` below `2 ^ w` is at most `y` when
`2 ^ (w + 1) ≤ p`. -/
theorem val_le_of_sub_add_lt [NeZero p] {w : ℕ} (hp : 2 ^ (w + 1) ≤ p) {x y : ZMod p}
    (hx : x.val < 2 ^ w) (h : (x - y + (2 ^ w - 1)).val < 2 ^ w) : x.val ≤ y.val := by
  refine Nat.not_lt.mp fun hxy ↦ ?_
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hcast : x - y + (2 ^ w - 1) = ((x.val - y.val + (2 ^ w - 1) : ℕ) : ZMod p) := by
    push_cast [Nat.cast_sub hxy.le, Nat.cast_sub hpos, ZMod.natCast_zmod_val]
    rfl
  rw [hcast, ZMod.val_natCast_of_lt (by rw [pow_succ] at hp; omega)] at h
  omega

/-! ### Signed values -/

/-- The signed integer that `a` stands for, in `[-off, off)` when it is there. -/
def zmodIntCast (off : ℕ) (a : ZMod p) : ℤ := if a.val < off then a.val else -((-a).val : ℤ)

/-- An integer in `[-off, off)` is the signed value of its residue when `2 * off ≤ p`. -/
theorem zmodIntCast_eq_of_repr [NeZero p] {off : ℕ} {a : ZMod p} {z : ℤ} (hp : 2 * off ≤ p)
    (h : (z : ZMod p) = a) (hlo : -(off : ℤ) ≤ z) (hhi : z < off) : zmodIntCast off a = z := by
  have ha : ((a.val : ℕ) : ℤ) = z % p := by rw [← h, ZMod.val_intCast]
  unfold zmodIntCast
  rcases le_or_gt 0 z with hz | hz
  · rw [Int.emod_eq_of_lt hz (by omega)] at ha
    rw [if_pos (by omega)]
    exact ha
  · have hzp : z % p = z + p := by
      rw [← Int.add_emod_right z p, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hzp] at ha
    have hna : (((-a).val : ℕ) : ℤ) = -z := by
      rw [← h, ← Int.cast_neg, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [if_neg (by omega), hna, neg_neg]

/-! ### Carries -/

/-- The bounds of the carry rows, from `n ≤ 2 ^ clog n`. -/
theorem carry_bounds (n w : ℕ) :
    2 * (n * 2 ^ (w + 1)) ≤ 2 ^ (w + Nat.clog 2 n + 2) ∧
      2 ^ w * 2 ^ (w + Nat.clog 2 n + 2) * 2 = 2 ^ (2 * w + Nat.clog 2 n + 3) := by
  refine ⟨?_, by ring⟩
  calc 2 * (n * 2 ^ (w + 1)) = n * 2 ^ (w + 2) := by ring
    _ ≤ 2 ^ Nat.clog 2 n * 2 ^ (w + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) n)
    _ = 2 ^ (w + Nat.clog 2 n + 2) := by ring

/-- Carries that end at zero telescope to a zero sum. -/
theorem sum_carry_telescope {n : ℕ} (B : ℤ) (E : ℕ → ℤ) (hn : 0 < n) (hE : E (n - 1) = 0) :
    ∑ i ∈ Finset.range n, (B * E i - if i = 0 then 0 else E (i - 1)) * B ^ i = 0 := by
  have hG : ∀ i ∈ Finset.range n, (B * E i - if i = 0 then 0 else E (i - 1)) * B ^ i =
      (if i + 1 = 0 then 0 else E (i + 1 - 1)) * B ^ (i + 1) -
        (if i = 0 then 0 else E (i - 1)) * B ^ i := fun i _ ↦ by
    rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, pow_succ]
    ring
  rw [Finset.sum_congr rfl hG,
    Finset.sum_range_sub (fun j ↦ (if j = 0 then 0 else E (j - 1)) * B ^ j),
    if_neg (by omega), hE, if_pos rfl]
  ring

/-- The carry rows give the integer identity `∑ Tᵢ·2^(wi) = 0` on the signed values of `t`. -/
theorem carry_sum_eq_zero [NeZero p] {n w : ℕ} (hn : 0 < n)
    (hp : 2 ^ (2 * w + Nat.clog 2 n + 4) ≤ p) (t c : ℕ → ZMod p)
    (heq : ∀ i < n - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i)
    (hrc : ∀ i < n - 1, (c i + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2))
    (hbase : t (n - 1) + (if n = 1 then 0 else c (n - 2)) = 0) :
    ∑ i ∈ Finset.range n,
      zmodIntCast (2 ^ (2 * w + Nat.clog 2 n + 3)) (t i) * (2 ^ w : ℤ) ^ i = 0 := by
  obtain ⟨hoff, hT⟩ := carry_bounds n w
  have hoff0 : 0 < n * 2 ^ (w + 1) := Nat.mul_pos hn (by positivity)
  have hp2 : 2 * 2 ^ (2 * w + Nat.clog 2 n + 3) ≤ p := by
    calc 2 * 2 ^ (2 * w + Nat.clog 2 n + 3) = 2 ^ (2 * w + Nat.clog 2 n + 4) := by ring
      _ ≤ p := hp
  set W := 2 ^ (w + Nat.clog 2 n + 2) with hW
  set T := 2 ^ (2 * w + Nat.clog 2 n + 3) with hT'
  set O := n * 2 ^ (w + 1) with hO
  -- the integer carries, zero past the last one
  let E : ℕ → ℤ := fun i ↦
    if i + 1 < n then ((c i + (n : ZMod p) * 2 ^ (w + 1)).val : ℤ) - (O : ℤ) else 0
  have hEc : ∀ i, i + 1 < n → ((E i : ℤ) : ZMod p) = c i := fun i hi ↦ by
    simp only [E, if_pos hi, hO]
    push_cast [ZMod.natCast_zmod_val]
    ring
  have hEb : ∀ i, -(W : ℤ) < E i ∧ E i < W := fun i ↦ by
    simp only [E]
    split_ifs with hi
    · have := hrc i (by omega)
      omega
    · have : 0 < W := by positivity
      omega
  have hB : (1 : ℤ) ≤ 2 ^ w := by exact_mod_cast Nat.one_le_two_pow
  have hTW : (T : ℤ) = 2 ^ w * W * 2 := by rw [← hT]; push_cast; ring
  have hcast : ∀ i < n, zmodIntCast T (t i) = 2 ^ w * E i - if i = 0 then 0 else E (i - 1) := by
    intro i hi
    have hBE := mul_lt_mul_of_pos_left (hEb i).2 (by positivity : (0 : ℤ) < 2 ^ w)
    have hBE' := mul_lt_mul_of_pos_left (hEb i).1 (by positivity : (0 : ℤ) < 2 ^ w)
    have hWB : (W : ℤ) ≤ 2 ^ w * W := le_mul_of_one_le_left (by positivity) hB
    refine zmodIntCast_eq_of_repr hp2 ?_ ?_ ?_
    · rcases Nat.lt_or_ge (i + 1) n with h1 | h1
      · have hc := heq i (by omega)
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [if_pos rfl] at hc ⊢
          push_cast
          rw [hEc 0 h1, hc]
          ring
        · rw [if_neg (by omega)] at hc ⊢
          push_cast
          rw [hEc i h1, hEc (i - 1) (by omega)]
          linear_combination -hc
      · obtain rfl : i = n - 1 := by omega
        have hE : E (n - 1) = 0 := by simp only [E]; rw [if_neg (by omega)]
        rw [hE]
        rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
        · rw [if_pos rfl] at hbase ⊢
          push_cast
          linear_combination -hbase
        · rw [if_neg (by omega)] at hbase
          rw [if_neg (by omega), show n - 1 - 1 = n - 2 by omega]
          push_cast
          rw [hEc (n - 2) (by omega)]
          linear_combination -hbase
    · split_ifs
      · linarith
      · linarith [hEb (i - 1)]
    · split_ifs
      · linarith
      · linarith [hEb (i - 1)]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hcast i (Finset.mem_range.mp hi)]]
  exact sum_carry_telescope _ E hn (by simp only [E]; rw [if_neg (by omega)])

/-! ### Polynomials -/

/-- The polynomial with coefficient vector `v`. -/
noncomputable def vpoly {R : Type*} [CommSemiring R] {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

section Poly

variable {R : Type*} [CommSemiring R]

/-- `vpoly v` evaluates to `∑ vᵢ·xⁱ`. -/
theorem eval_vpoly {n : ℕ} (v : Fin n → R) (x : R) :
    (vpoly v).eval x = ∑ i : Fin n, v i * x ^ (i : ℕ) := by
  simp [vpoly, eval_finsetSum]

/-- `vpoly` of `n` coefficients has degree below `n`. -/
theorem degree_vpoly_lt {n : ℕ} (v : Fin n → R) : (vpoly v).degree < n :=
  degree_sum_fin_lt v

/-- The coefficients of `vpoly v` are those of `v`, then zero. -/
theorem coeff_vpoly {n : ℕ} (v : Fin n → R) (j : ℕ) :
    (vpoly v).coeff j = if h : j < n then v ⟨j, h⟩ else 0 := by
  simp only [vpoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      simp [show j ≠ (b : ℕ) from fun e ↦ hb (Fin.ext e.symm)]
    · simp
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [show j ≠ (b : ℕ) by omega]

/-- `vpoly` commutes with ring maps. -/
theorem map_vpoly {S : Type*} [CommSemiring S] (f : R →+* S) {n : ℕ} (v : Fin n → R) :
    (vpoly v).map f = vpoly fun i ↦ f (v i) := by
  simp [vpoly, Polynomial.map_sum]

end Poly

section Domain

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- The product of two `vpoly`s of `k` coefficients has degree below `2k - 1`. -/
theorem degree_mul_vpoly_lt {k : ℕ} (a b : Fin k → R) :
    (vpoly a * vpoly b).degree < ((2 * k - 1 : ℕ) : WithBot ℕ) := by
  by_cases ha0 : vpoly a = 0
  · simp [ha0]
  by_cases hb0 : vpoly b = 0
  · simp [hb0]
  have ha := degree_vpoly_lt a
  have hb := degree_vpoly_lt b
  rw [degree_eq_natDegree ha0] at ha
  rw [degree_eq_natDegree hb0] at hb
  rw [degree_mul, degree_eq_natDegree ha0, degree_eq_natDegree hb0]
  norm_cast at *
  omega

/-- The rows' polynomial `a·b - p'·q - r` has degree below `2k - 1`. -/
theorem degree_rows_lt {k : ℕ} (a b p' q r : Fin k → R) :
    (vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r).degree <
      ((2 * k - 1 : ℕ) : WithBot ℕ) := by
  refine (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt
    (max_lt (degree_mul_vpoly_lt a b) (degree_mul_vpoly_lt p' q))) ?_)
  exact (degree_vpoly_lt r).trans_le (by exact_mod_cast (by omega : k ≤ 2 * k - 1))

end Domain

section Field

variable [Fact p.Prime]

/-- The points `0, …, n - 1` are distinct in `ZMod p` when `n ≤ p`. -/
theorem card_points {n : ℕ} (hn : n ≤ p) :
    ((Finset.range n).image (fun i : ℕ ↦ (i : ZMod p))).card = n := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have := congrArg ZMod.val hij
  simp only [ZMod.val_natCast] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- Two polynomials of degree below `n ≤ p` that agree at `0, …, n - 1` are equal. -/
theorem eq_of_eval_range {n : ℕ} (f g : (ZMod p)[X]) (hf : f.degree < n) (hg : g.degree < n)
    (hn : n ≤ p) (h : ∀ i < n, f.eval (i : ZMod p) = g.eval (i : ZMod p)) : f = g := by
  refine eq_of_degrees_lt_of_eval_finset_eq ((Finset.range n).image (fun i : ℕ ↦ (i : ZMod p)))
    (by rwa [card_points hn]) (by rwa [card_points hn]) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact h i (Finset.mem_range.mp hi)

/-- The `ab` and inner rows at `0, …, 2k - 2` give `t = a·b - p'·q - r` as polynomials. -/
theorem coeff_identity {k : ℕ} (hk : 2 * k - 1 ≤ p) (a b p' q r : Fin k → ZMod p)
    (ab t : Fin (2 * k - 1) → ZMod p)
    (hab : ∀ x < 2 * k - 1, (∑ i, a i * (x : ZMod p) ^ (i : ℕ)) *
      (∑ i, b i * (x : ZMod p) ^ (i : ℕ)) = ∑ j, ab j * (x : ZMod p) ^ (j : ℕ))
    (ht : ∀ x < 2 * k - 1, ∑ j, t j * (x : ZMod p) ^ (j : ℕ) =
      ∑ j, ab j * (x : ZMod p) ^ (j : ℕ) - ((∑ i, p' i * (x : ZMod p) ^ (i : ℕ)) *
        (∑ i, q i * (x : ZMod p) ^ (i : ℕ)) + ∑ i, r i * (x : ZMod p) ^ (i : ℕ))) :
    vpoly t = vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r := by
  refine eq_of_eval_range _ _ (degree_vpoly_lt t) (degree_rows_lt a b p' q r) hk fun x hx ↦ ?_
  simp only [eval_sub, eval_mul, eval_vpoly]
  rw [ht x hx, ← hab x hx]
  ring

end Field

/-! ### The integer identity -/

/-- The `j`-th coefficient of a product of `vpoly`s with coefficients in `[0, M]` lies in
`[0, (j + 1)·M²]`. -/
theorem coeff_mul_vpoly_le {k : ℕ} {M : ℤ} (hM : 0 ≤ M) (f g : Fin k → ℤ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ M) (j : ℕ) :
    0 ≤ (vpoly f * vpoly g).coeff j ∧ (vpoly f * vpoly g).coeff j ≤ (j + 1) * (M * M) := by
  have hc : ∀ v : Fin k → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ M) →
      ∀ i, 0 ≤ (vpoly v).coeff i ∧ (vpoly v).coeff i ≤ M := by
    intro v hv i
    rw [coeff_vpoly]
    split_ifs
    · exact hv _
    · exact ⟨le_rfl, hM⟩
  rw [coeff_mul]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hc f hf _).1 (hc g hg _).1, ?_⟩
  calc ∑ x ∈ Finset.antidiagonal j, (vpoly f).coeff x.1 * (vpoly g).coeff x.2
      ≤ ∑ _x ∈ Finset.antidiagonal j, M * M :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul (hc f hf _).2 (hc g hg _).2 (hc g hg _).1 hM
    _ = (j + 1) * (M * M) := by simp

/-- The coefficients of the rows' polynomial on limbs below `2 ^ w` lie in `[-T, T)` for
`T = 2 ^ (2w + clog (2k - 1) + 3)`. -/
theorem coeff_rows_bound {w k : ℕ} (a b p' q r : Fin k → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i < 2 ^ w)
    (hb : ∀ i, 0 ≤ b i ∧ b i < 2 ^ w) (hp' : ∀ i, 0 ≤ p' i ∧ p' i < 2 ^ w)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 2 ^ w) (hr : ∀ i, 0 ≤ r i ∧ r i < 2 ^ w) {j : ℕ}
    (hj : j < 2 * k - 1) :
    -((2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3) : ℕ) : ℤ) ≤
        (vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r).coeff j ∧
      (vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r).coeff j <
        ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3) : ℕ) : ℤ) := by
  have hB : (1 : ℤ) ≤ 2 ^ w := by exact_mod_cast Nat.one_le_two_pow
  have hM : (0 : ℤ) ≤ 2 ^ w - 1 := by linarith
  have hle : ∀ v : Fin k → ℤ, (∀ i, 0 ≤ v i ∧ v i < 2 ^ w) → ∀ i, 0 ≤ v i ∧ v i ≤ 2 ^ w - 1 :=
    fun v hv i ↦ ⟨(hv i).1, by linarith [(hv i).2]⟩
  have hN : ((j : ℤ) + 1) * ((2 ^ w - 1) * (2 ^ w - 1)) ≤
      ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1)) : ℕ) : ℤ) := by
    have hJ : ((j : ℤ) + 1) ≤ 2 ^ Nat.clog 2 (2 * k - 1) := by
      exact_mod_cast (show j + 1 ≤ 2 ^ Nat.clog 2 (2 * k - 1) from
        le_trans (by omega) (Nat.le_pow_clog (by norm_num) _))
    have hMM : ((2 : ℤ) ^ w - 1) * (2 ^ w - 1) ≤ 2 ^ w * 2 ^ w :=
      mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ zero_le_one) hM (by positivity)
    calc ((j : ℤ) + 1) * ((2 ^ w - 1) * (2 ^ w - 1))
        ≤ 2 ^ Nat.clog 2 (2 * k - 1) * (2 ^ w * 2 ^ w) :=
          mul_le_mul hJ hMM (mul_nonneg hM hM) (by positivity)
      _ = _ := by push_cast; ring
  have hR : (2 : ℤ) ^ w - 1 ≤ ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1)) : ℕ) : ℤ) := by
    have : 2 ^ w ≤ 2 ^ (2 * w + Nat.clog 2 (2 * k - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2 ^ w : ℕ) : ℤ) ≤ ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1)) : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hT : ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3) : ℕ) : ℤ) =
      8 * ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1)) : ℕ) : ℤ) := by push_cast; ring
  have hNpos : (0 : ℤ) < ((2 ^ (2 * w + Nat.clog 2 (2 * k - 1)) : ℕ) : ℤ) := by positivity
  obtain ⟨h1, h2⟩ := coeff_mul_vpoly_le hM a b (hle a ha) (hle b hb) j
  obtain ⟨h3, h4⟩ := coeff_mul_vpoly_le hM p' q (hle p' hp') (hle q hq) j
  have h5 : 0 ≤ (vpoly r).coeff j ∧ (vpoly r).coeff j ≤ 2 ^ w - 1 := by
    rw [coeff_vpoly]
    split_ifs
    · exact hle r hr _
    · exact ⟨le_rfl, hM⟩
  rw [coeff_sub, coeff_sub, hT]
  constructor
  · linarith [h4.trans hN, h5.2.trans hR]
  · linarith [h2.trans hN]

/-- Range-checked limbs whose rows and carries hold satisfy `A·B = P·Q + R`. -/
theorem mul_eq_of_rows [NeZero p] {w k : ℕ} (hp : 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p)
    (a b p' q r : Fin k → ZMod p) (t : ℕ → ZMod p)
    (ha : ∀ i, (a i).val < 2 ^ w) (hb : ∀ i, (b i).val < 2 ^ w) (hp' : ∀ i, (p' i).val < 2 ^ w)
    (hq : ∀ i, (q i).val < 2 ^ w) (hr : ∀ i, (r i).val < 2 ^ w)
    (ht : vpoly (fun j : Fin (2 * k - 1) ↦ t j) =
      vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r)
    (hcarry : ∑ i ∈ Finset.range (2 * k - 1),
      zmodIntCast (2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3)) (t i) * (2 ^ w : ℤ) ^ i = 0) :
    limbsSum w a * limbsSum w b = limbsSum w p' * limbsSum w q + limbsSum w r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [limbsSum]
  have hp2 : 2 * 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3) ≤ p := by
    calc 2 * 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3)
        = 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) := by ring
      _ ≤ p := hp
  let L : (Fin k → ZMod p) → Fin k → ℤ := fun v i ↦ ((v i).val : ℤ)
  have hL : ∀ v : Fin k → ZMod p, (∀ i, (v i).val < 2 ^ w) → ∀ i, 0 ≤ L v i ∧ L v i < 2 ^ w :=
    fun v hv i ↦ ⟨Int.natCast_nonneg _, by simp only [L]; exact_mod_cast hv i⟩
  set F : ℤ[X] := vpoly (L a) * vpoly (L b) - vpoly (L p') * vpoly (L q) - vpoly (L r) with hF
  have hmap : F.map (Int.castRingHom (ZMod p)) = vpoly (fun j : Fin (2 * k - 1) ↦ t j) := by
    rw [ht, hF]
    simp [map_vpoly, L]
  have hcast : ∀ j < 2 * k - 1,
      zmodIntCast (2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 3)) (t j) = F.coeff j := by
    intro j hj
    have hj' := congrArg (fun P ↦ P.coeff j) hmap
    simp only [coeff_map, coeff_vpoly, dif_pos hj, eq_intCast] at hj'
    obtain ⟨hlo, hhi⟩ := coeff_rows_bound (L a) (L b) (L p') (L q) (L r) (hL a ha) (hL b hb)
      (hL p' hp') (hL q hq) (hL r hr) hj
    exact zmodIntCast_eq_of_repr hp2 hj' hlo hhi
  have hdeg : F.natDegree < 2 * k - 1 := by
    by_cases hF0 : F = 0
    · rw [hF0, natDegree_zero]
      omega
    · exact (natDegree_lt_iff_degree_lt hF0).mpr (degree_rows_lt _ _ _ _ _)
  have hsum : ∑ i ∈ Finset.range (2 * k - 1), F.coeff i * (2 ^ w : ℤ) ^ i = 0 := by
    rw [← hcarry]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hcast j (Finset.mem_range.mp hj)]
  have heval := eval_eq_sum_range' hdeg (2 ^ w : ℤ)
  rw [hsum] at heval
  simp only [hF, eval_sub, eval_mul, eval_vpoly, L] at heval
  have h : ((limbsSum w a * limbsSum w b : ℕ) : ℤ) =
      ((limbsSum w p' * limbsSum w q + limbsSum w r : ℕ) : ℤ) := by
    push_cast [limbsSum]
    linear_combination heval
  exact Nat.cast_injective h

/-! ### The honest carries -/

/-- The integer carry out of limb `i` of the coefficients `F` in base `B`, which is
`-∑_{j>i} Fⱼ·B^(j-i-1)`. -/
def carryInt (B : ℤ) (n : ℕ) (F : ℕ → ℤ) (i : ℕ) : ℤ :=
  -∑ j ∈ Finset.range (n - 1 - i), F (i + 1 + j) * B ^ j

/-- The carry out of the last limb is zero. -/
theorem carryInt_last (B : ℤ) (n : ℕ) (F : ℕ → ℤ) : carryInt B n F (n - 1) = 0 := by
  simp [carryInt]

/-- When `∑ Fⱼ·Bʲ = 0` the first carry times `B` is the first coefficient. -/
theorem mul_carryInt_zero {B : ℤ} {n : ℕ} {F : ℕ → ℤ} (hn : 0 < n)
    (hsum : ∑ j ∈ Finset.range n, F j * B ^ j = 0) : B * carryInt B n F 0 = F 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ'] at hsum
  have h : ∑ j ∈ Finset.range m, F (j + 1) * B ^ (j + 1) =
      B * ∑ j ∈ Finset.range m, F (0 + 1 + j) * B ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.zero_add, Nat.add_comm 1 j, pow_succ]; ring
  simp only [carryInt, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one] at hsum ⊢
  linarith

/-- Each later carry times `B` is its coefficient plus the carry before it. -/
theorem mul_carryInt_succ {B : ℤ} {n : ℕ} {F : ℕ → ℤ} {i : ℕ} (hi : i + 1 < n) :
    B * carryInt B n F (i + 1) = F (i + 1) + carryInt B n F i := by
  have h : ∑ j ∈ Finset.range (n - 1 - (i + 1)), F (i + 1 + (j + 1)) * B ^ (j + 1) =
      B * ∑ j ∈ Finset.range (n - 1 - (i + 1)), F (i + 1 + 1 + j) * B ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show i + 1 + (j + 1) = i + 1 + 1 + j by omega, pow_succ]
      ring
  unfold carryInt
  rw [show n - 1 - i = n - 1 - (i + 1) + 1 by omega, Finset.sum_range_succ', h]
  simp only [Nat.add_zero, pow_zero, mul_one]
  ring

/-- Carries of coefficients at most `(B - 1)·M` in size with `∑ Fⱼ·Bʲ = 0` are at most `M` in
size. -/
theorem abs_carryInt_le {B M : ℤ} {n : ℕ} {F : ℕ → ℤ} (hB : 0 < B) (hM : 0 ≤ M) (hn : 0 < n)
    (hsum : ∑ j ∈ Finset.range n, F j * B ^ j = 0) (hF : ∀ j < n, |F j| ≤ (B - 1) * M) :
    ∀ i, |carryInt B n F i| ≤ M
  | 0 => by
    have h0 := hF 0 hn
    rw [← mul_carryInt_zero hn hsum, abs_mul, abs_of_pos hB] at h0
    nlinarith [abs_nonneg (carryInt B n F 0)]
  | i + 1 => by
    by_cases hi : i + 1 < n
    · have ih := abs_carryInt_le hB hM hn hsum hF i
      have h2 : B * |carryInt B n F (i + 1)| ≤ B * M :=
        calc B * |carryInt B n F (i + 1)| = |B * carryInt B n F (i + 1)| := by
              rw [abs_mul, abs_of_pos hB]
          _ = |F (i + 1) + carryInt B n F i| := by rw [mul_carryInt_succ hi]
          _ ≤ |F (i + 1)| + |carryInt B n F i| := abs_add_le _ _
          _ ≤ (B - 1) * M + M := add_le_add (hF (i + 1) hi) ih
          _ = B * M := by ring
      exact le_of_mul_le_mul_left h2 hB
    · have h0 : carryInt B n F (i + 1) = 0 := by
        simp [carryInt, show n - 1 - (i + 1) = 0 by omega]
      rw [h0, abs_zero]
      exact hM

/-- `2 ^ w` is not zero in `ZMod p` when `2 ^ w < p`. -/
theorem zmod_two_pow_ne_zero {w : ℕ} (h : 2 ^ w < p) : (2 : ZMod p) ^ w ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  have hc : (2 : ZMod p) ^ w = ((2 ^ w : ℕ) : ZMod p) := by norm_cast
  rw [ZMod.val_zero, hc, ZMod.val_natCast_of_lt h] at hv
  exact absurd hv (by positivity)

section HonestCarries

variable [Fact p.Prime]

/-- Carries that satisfy the carry rows over a lift of `t` to integers with `∑ Fⱼ·2^(wj) = 0` and
small coefficients satisfy the range checks and the overflow row. -/
theorem carry_rows_of_lift {n w : ℕ} (hn : 0 < n) (hp : 2 ^ (w + Nat.clog 2 n + 2) ≤ p)
    (F : ℕ → ℤ) (hsum : ∑ j ∈ Finset.range n, F j * (2 ^ w : ℤ) ^ j = 0)
    (hF : ∀ j < n, |F j| ≤ (2 ^ w - 1) * (n * (2 ^ w - 1) + 1)) (t c : ℕ → ZMod p)
    (ht : ∀ j < n, t j = F j)
    (heq : ∀ i < n - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i) :
    (∀ i < n - 1, (c i + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2)) ∧
      t (n - 1) + (if n = 1 then 0 else c (n - 2)) = 0 := by
  have hW1 : 1 ≤ 2 ^ (w + Nat.clog 2 n + 2) := Nat.one_le_two_pow
  haveI : NeZero p := ⟨by omega⟩
  have hwp : 2 ^ w < p :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hp
  have h2 := zmod_two_pow_ne_zero hwp
  have hX : (1 : ℤ) ≤ 2 ^ w := by exact_mod_cast Nat.one_le_two_pow
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hM : (0 : ℤ) ≤ n * (2 ^ w - 1) + 1 := by nlinarith
  have hbound := abs_carryInt_le (by positivity) hM hn hsum (by simpa using hF)
  have hc : ∀ i < n - 1, c i = (carryInt (2 ^ w) n F i : ZMod p) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h := heq 0 hi
      rw [if_pos rfl, ht 0 hn, ← mul_carryInt_zero hn hsum] at h
      push_cast at h
      exact (mul_left_cancel₀ h2 h).symm
    | succ i ih =>
      intro hi
      have h := heq (i + 1) hi
      rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, ht (i + 1) (by omega), ih (by omega),
        ← Int.cast_add, ← mul_carryInt_succ (by omega)] at h
      push_cast at h
      exact (mul_left_cancel₀ h2 h).symm
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hb := abs_le.mp (hbound i)
    have hclog : (n : ℤ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
    have hnX : (n : ℤ) * 2 ^ w ≤ 2 ^ Nat.clog 2 n * 2 ^ w :=
      mul_le_mul_of_nonneg_right hclog (by positivity)
    have hnX1 : (1 : ℤ) ≤ n * 2 ^ w := one_le_mul_of_one_le_of_one_le hn1 hX
    have hpow : (2 : ℤ) ^ (w + Nat.clog 2 n + 2) = 2 ^ Nat.clog 2 n * 2 ^ w * 4 := by ring
    have hpow1 : (2 : ℤ) ^ (w + 1) = 2 * 2 ^ w := by ring
    set v : ℤ := carryInt (2 ^ w) n F i + n * 2 ^ (w + 1) with hv
    have hcast : c i + (n : ZMod p) * 2 ^ (w + 1) = ((v : ℤ) : ZMod p) := by
      rw [hc i hi, hv]
      push_cast
      ring
    have hv0 : 0 ≤ v := by rw [hv, hpow1]; nlinarith
    have hvW : v < 2 ^ (w + Nat.clog 2 n + 2) := by rw [hv, hpow1, hpow]; nlinarith
    have hvp : v < p := lt_of_lt_of_le hvW (by exact_mod_cast hp)
    have hval := ZMod.val_intCast (n := p) v
    rw [Int.emod_eq_of_lt hv0 (by exact_mod_cast hvp)] at hval
    rw [hcast]
    have : (((v : ZMod p).val : ℕ) : ℤ) < (2 : ℤ) ^ (w + Nat.clog 2 n + 2) := by
      rw [hval]
      exact hvW
    exact_mod_cast this
  · rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      have h := mul_carryInt_zero hn hsum
      rw [show carryInt (2 ^ w) 1 F 0 = 0 from carryInt_last _ 1 F, mul_zero] at h
      rw [if_pos rfl, add_zero, ht 0 hn, ← h, Int.cast_zero]
    · have h := mul_carryInt_succ (B := (2 : ℤ) ^ w) (n := n) (F := F) (i := n - 2) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega, carryInt_last, mul_zero] at h
      rw [if_neg (show n ≠ 1 by omega), hc (n - 2) (by omega), ht (n - 1) (by omega),
        ← Int.cast_add, ← h, Int.cast_zero]

/-- On limbs below `2 ^ w` with `A·B = P·Q + R`, carries that satisfy the carry rows over the rows'
polynomial `t` satisfy the range checks and the overflow row. -/
theorem carry_rows_of_divMod {w k : ℕ} (hp : 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p)
    (hk : 0 < k) (a b p' q r : Fin k → ZMod p) (ha : ∀ i, (a i).val < 2 ^ w)
    (hb : ∀ i, (b i).val < 2 ^ w) (hp' : ∀ i, (p' i).val < 2 ^ w)
    (hq : ∀ i, (q i).val < 2 ^ w) (hr : ∀ i, (r i).val < 2 ^ w)
    (hdiv : limbsSum w a * limbsSum w b = limbsSum w p' * limbsSum w q + limbsSum w r)
    (t c : ℕ → ZMod p)
    (ht : vpoly (fun j : Fin (2 * k - 1) ↦ t j) =
      vpoly a * vpoly b - vpoly p' * vpoly q - vpoly r)
    (heq : ∀ i < 2 * k - 1 - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i) :
    (∀ i < 2 * k - 1 - 1, (c i + ((2 * k - 1 : ℕ) : ZMod p) * 2 ^ (w + 1)).val <
        2 ^ (w + Nat.clog 2 (2 * k - 1) + 2)) ∧
      t (2 * k - 1 - 1) + (if 2 * k - 1 = 1 then 0 else c (2 * k - 1 - 2)) = 0 := by
  have hpos : 1 ≤ 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) := Nat.one_le_two_pow
  haveI : NeZero p := ⟨by omega⟩
  let L : (Fin k → ZMod p) → Fin k → ℤ := fun v i ↦ ((v i).val : ℤ)
  set F : ℤ[X] := vpoly (L a) * vpoly (L b) - vpoly (L p') * vpoly (L q) - vpoly (L r) with hF
  have hmap : F.map (Int.castRingHom (ZMod p)) = vpoly (fun j : Fin (2 * k - 1) ↦ t j) := by
    rw [ht, hF]
    simp [map_vpoly, L]
  have ht' : ∀ j < 2 * k - 1, t j = ((F.coeff j : ℤ) : ZMod p) := by
    intro j hj
    have hj' := congrArg (fun P ↦ P.coeff j) hmap
    simp only [coeff_map, coeff_vpoly, dif_pos hj, eq_intCast] at hj'
    exact hj'.symm
  have hdeg : F.natDegree < 2 * k - 1 := by
    by_cases hF0 : F = 0
    · rw [hF0, natDegree_zero]
      omega
    · exact (natDegree_lt_iff_degree_lt hF0).mpr (degree_rows_lt _ _ _ _ _)
  have hsum : ∑ j ∈ Finset.range (2 * k - 1), F.coeff j * (2 ^ w : ℤ) ^ j = 0 := by
    rw [← eval_eq_sum_range' hdeg]
    simp only [hF, eval_sub, eval_mul, eval_vpoly, L]
    have h : ((limbsSum w a * limbsSum w b : ℕ) : ℤ) =
        ((limbsSum w p' * limbsSum w q + limbsSum w r : ℕ) : ℤ) := by rw [hdiv]
    push_cast [limbsSum] at h
    linear_combination h
  have hX : (1 : ℤ) ≤ 2 ^ w := by exact_mod_cast Nat.one_le_two_pow
  have hM : (0 : ℤ) ≤ 2 ^ w - 1 := by linarith
  have hle : ∀ v : Fin k → ZMod p, (∀ i, (v i).val < 2 ^ w) →
      ∀ i, 0 ≤ L v i ∧ L v i ≤ 2 ^ w - 1 := fun v hv i ↦ by
    have : ((v i).val : ℤ) < 2 ^ w := by exact_mod_cast hv i
    exact ⟨Int.natCast_nonneg _, by simp only [L]; linarith⟩
  have hbound : ∀ j < 2 * k - 1,
      |F.coeff j| ≤ (2 ^ w - 1) * (((2 * k - 1 : ℕ) : ℤ) * (2 ^ w - 1) + 1) := by
    intro j hj
    obtain ⟨h1, h2⟩ := coeff_mul_vpoly_le hM (L a) (L b) (hle a ha) (hle b hb) j
    obtain ⟨h3, h4⟩ := coeff_mul_vpoly_le hM (L p') (L q) (hle p' hp') (hle q hq) j
    have h5 : 0 ≤ (vpoly (L r)).coeff j ∧ (vpoly (L r)).coeff j ≤ 2 ^ w - 1 := by
      rw [coeff_vpoly]
      split_ifs
      · exact hle r hr _
      · exact ⟨le_rfl, hM⟩
    have hj1 : (j : ℤ) + 1 ≤ ((2 * k - 1 : ℕ) : ℤ) := by exact_mod_cast hj
    have hjM := mul_le_mul_of_nonneg_right hj1 (mul_nonneg hM hM)
    rw [hF, coeff_sub, coeff_sub, abs_le]
    constructor <;> nlinarith
  exact carry_rows_of_lift (by omega)
    ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hp) (fun j ↦ F.coeff j) hsum hbound t c
    ht' heq

end HonestCarries

/-! ### The honest check_lt flags -/

/-- From the top limb, check_lt's flag `1`, or `0` with `R < P`, keeps that invariant, and the
limb's input is below `2 ^ w`. -/
theorem ltFlag_step {w k : ℕ} (hw : 2 ^ w ≤ p) {r p' : Fin (k + 1) → ZMod p}
    (hp' : ∀ i, (p' i).val < 2 ^ w) {L z : ZMod p}
    (hL : L = 1 ∨ L = 0 ∧ limbsSum w r < limbsSum w p')
    (hz : z = if r (Fin.last k) - p' (Fin.last k) = 0 then 1 else 0) :
    ((1 - L) * (r (Fin.last k) - p' (Fin.last k) + (2 ^ w - 1))).val < 2 ^ w ∧
      (L + (1 - z) - L * (1 - z) = 1 ∨ L + (1 - z) - L * (1 - z) = 0 ∧
        limbsSum w (fun i ↦ r i.castSucc) < limbsSum w (fun i ↦ p' i.castSucc)) := by
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  haveI : NeZero p := ⟨by omega⟩
  rcases hL with rfl | ⟨rfl, hlt⟩
  · refine ⟨?_, Or.inl (by ring)⟩
    rw [sub_self, zero_mul, ZMod.val_zero]
    omega
  · rw [limbsSum_castSucc, limbsSum_castSucc] at hlt
    have hP := limbsSum_lt (fun i ↦ p' i.castSucc) fun i ↦ hp' i.castSucc
    have hy := hp' (Fin.last k)
    have hxy : (r (Fin.last k)).val ≤ (p' (Fin.last k)).val := by
      refine Nat.not_lt.mp fun h ↦ ?_
      have := Nat.mul_le_mul_right ((2 ^ w) ^ k) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    have hcast : r (Fin.last k) - p' (Fin.last k) + (2 ^ w - 1) =
        (((r (Fin.last k)).val + (2 ^ w - 1) - (p' (Fin.last k)).val : ℕ) : ZMod p) := by
      push_cast [Nat.cast_sub (show (p' (Fin.last k)).val ≤ (r (Fin.last k)).val + (2 ^ w - 1) by
        omega), Nat.cast_sub hpos, ZMod.natCast_zmod_val]
      ring
    refine ⟨?_, ?_⟩
    · rw [sub_zero, one_mul, hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
    · subst hz
      by_cases heq : r (Fin.last k) - p' (Fin.last k) = 0
      · rw [if_pos heq]
        refine Or.inr ⟨by ring, ?_⟩
        rw [sub_eq_zero.mp heq] at hlt
        omega
      · rw [if_neg heq]
        exact Or.inl (by ring)

/-- After the last limb, check_lt's invariant leaves the flag `1`. -/
theorem ltFlag_base {w : ℕ} {r p' : Fin 0 → ZMod p} {L : ZMod p}
    (hL : L = 1 ∨ L = 0 ∧ limbsSum w r < limbsSum w p') : L = 1 := by
  simpa [limbsSum] using hL

end Clap.SoundComplete
