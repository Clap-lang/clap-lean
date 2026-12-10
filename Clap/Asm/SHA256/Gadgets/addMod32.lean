import Clap.Lang.Data.FArray.bits2num
import Clap.Lang.Data.Widths
import Clap.Lang.Gate.num2bits
import Clap.Util.BitVec
import Clap.Lang.Core.Combinators.foldlM
import Clap.Lang.Data.FArray.normalized

namespace Clap.Lang

variable {p : ℕ}

def addMod32 {n : ℕ} (cw : ℕ) (xs : Vector (F32 p) n) : ClapM p (F32 p) := do
  let s ← xs.foldlM (fun acc x ↦ do acc + (←FArray.bits2num x)) (←mkF 0)
  let bits ← num2bits (32 + cw) s
  return (bits.take 32).cast (by grind)

lemma FArray.toNum_toBits {w : ℕ} (x : BitVec w) :
  FArray.toNum (p := p) x.toBits = (x.toNat : ZMod p) := by
  rw [FArray.toNum_eq_ofBoolListLE, BitVec.toBits]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < w
  · simp [h, BitVec.getLsbD_eq_getElem]
  · simp [h, BitVec.getLsbD_of_ge x i (by omega)]

private lemma foldl_toNum_aux (l : List (BitVec 32)) (init : ZMod p) :
  (l.map BitVec.toBits).foldl (fun acc b ↦ acc + FArray.toNum (p := p) b) init =
    init + ((l.map BitVec.toNat).sum : ZMod p) := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.foldl_cons, ih, FArray.toNum_toBits, List.map_cons, List.sum_cons]
    push_cast
    ring

private lemma sum_toNat_aux (l : List (BitVec 32)) :
  l.sum.toNat = (l.map BitVec.toNat).sum % 2 ^ 32 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, BitVec.toNat_add, ih, List.map_cons, List.sum_cons]
    omega

private lemma sum_toNat_le (l : List (BitVec 32)) :
  (l.map BitVec.toNat).sum ≤ l.length * (2 ^ 32 - 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := x.isLt
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

namespace addMod32

variable {n : ℕ} (xs : Vector (BitVec 32) n)

abbrev fieldSum : ZMod p :=
  (xs.map BitVec.toBits).foldl (fun acc b ↦ acc + FArray.toNum (p := p) b) 0

abbrev natSum : ℕ := (xs.toList.map BitVec.toNat).sum

lemma fieldSum_eq : fieldSum (p := p) xs = (natSum xs : ZMod p) := by
  rw [fieldSum, ← Vector.foldl_toList, Vector.toList_map, foldl_toNum_aux, zero_add]

lemma natSum_le : natSum xs ≤ n * (2 ^ 32 - 1) := by
  simpa using sum_toNat_le xs.toList

lemma val_fieldSum [p.AtLeastTwo] (h_p : n * 2 ^ 32 ≤ p) : (fieldSum (p := p) xs).val = natSum xs := by
  rw [fieldSum_eq, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := natSum_le xs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : natSum xs = 0 := by omega
    rw [this]; exact Nat.pos_of_neZero p
  · calc natSum xs ≤ n * (2 ^ 32 - 1) := this
      _ < n * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left (by norm_num) hn
      _ ≤ p := h_p

lemma natSum_lt {cw : ℕ} (h_cw : n ≤ 2 ^ cw) : natSum xs < 2 ^ (32 + cw) := by
  calc natSum xs ≤ n * (2 ^ 32 - 1) := natSum_le xs
    _ ≤ 2 ^ cw * (2 ^ 32 - 1) := Nat.mul_le_mul_right _ h_cw
    _ < 2 ^ cw * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.two_pow_pos cw)
    _ = 2 ^ (32 + cw) := by rw [pow_add, Nat.mul_comm]

lemma toNat_sum : xs.sum.toNat = natSum xs % 2 ^ 32 := by
  rw [← Vector.sum_toList, sum_toNat_aux]

lemma bits_eq [p.AtLeastTwo] {w : ℕ} {i : ℕ} (h_p : n * 2 ^ 32 ≤ p) (h₁ : i < 32) (h₂ : i < w) :
  ((num2bitsLsbPureV w (fieldSum (p := p) xs))[i] == 1) = xs.sum[i] := by
  haveI : Fact (1 < p) := ⟨Nat.AtLeastTwo.one_lt⟩
  rw [num2bitsLsbPureV_getElem, val_fieldSum xs h_p, BitVec.getElem_eq_testBit_toNat, toNat_sum,
    Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [h₁, decide_true, Bool.true_and]
  rcases Nat.mod_two_eq_zero_or_one (natSum xs / 2 ^ i) with h | h <;> simp [h]

lemma convertsM
  [p.AtLeastTwo]
  {n cw : ℕ}
  {state : ClapMState p}
  {xs : Vector (F32 p) n}
  {xs_val : Vector (BitVec 32) n}
  (h₁ : n ≤ 2 ^ cw)
  (h₂ : n * 2 ^ 32 ≤ p)
  (h₃ : ∀ i : Fin n, FArray.NormalizedWithValues state xs[i] xs_val[i]) :
  ConvertsM FArray.conversion (addMod32 cw xs) state xs_val.sum.toBits True := by
  have h_add : ∀ {state' : ClapMState p} {acc acc_val} {x : F32 p} {x_val},
      Converts F.conversion state' acc acc_val → Converts FArray.conversion state' x x_val →
      ConvertsM F.conversion (do acc + (←FArray.bits2num x)) state'
        (acc_val + FArray.toNum x_val) True := by
    intro state' acc acc_val x x_val h_acc h_x
    step FArray.bits2num.convertsM h_x as b
    apply convertsM_of_convertsM (mkAdd.convertsM h_acc h_b) rfl
    simp
  have h_mkF := mkF.convertsM (state := state) (a := (0 : ZMod p))
  have h₃ := fun i ↦ converts_skip h_mkF (h₃ i)
  unfold addMod32
  step h_mkF as acc0
  have h_fold := convertsM_foldlM (C_acc := F.conversion) (C_elem := FArray.conversion)
    (f_spec := fun acc b ↦ acc + FArray.toNum (p := p) b)
    (vals := xs_val.map BitVec.toBits)
    (fun i ↦ by simpa using h₃ i) h_acc0 h_add
  step h_fold as s
  have h_bits := num2bits.convertsM (w := 32 + cw) h_s
  refine convertsM_bind h_bits ?_ (fun _ ↦ ?_)
  · apply convertsM_pure
    · refine converts_of_converts
        (FArray.converts_vector_cast (FArray.converts_take h_bits.result) (by omega)) ?_
      ext i hi
      simp only [Vector.getElem_cast, Vector.getElem_take, Vector.getElem_map, BitVec.getElem_toBits]
      exact bits_eq xs_val h₂ hi (by omega)
    · exact fun _ _ _ ↦ trivial
  · have h_lt := natSum_lt xs_val h₁
    rw [← val_fieldSum xs_val h₂] at h_lt
    exact h_lt

end addMod32

end Clap.Lang
