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

end Clap.SoundComplete
