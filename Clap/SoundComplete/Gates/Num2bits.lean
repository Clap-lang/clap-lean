import Clap.SoundComplete.Gates.Rows

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ} {σ σ' : HashConsSt p} {s s' w : ℕ} {e : ExprRef} {bits rows : Array ExprRef}

/-- The bit vector as a list is the bit list. -/
theorem toList_num2bitsLsbPureV (w : ℕ) (x : ZMod p) :
    (num2bitsLsbPureV w x).toList = num2bitsLsbPure w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [num2bitsLsbPureV_succ, ih]; rfl

/-- An entry of the bit vector is the same entry of the bit list. -/
theorem getElem_num2bitsLsbPureV {w i : ℕ} (x : ZMod p) (hi : i < w) :
    (num2bitsLsbPureV w x)[i] =
      (num2bitsLsbPure w x)[i]'(by rw [num2bitsLsbPure_length]; exact hi) := by
  simp only [← toList_num2bitsLsbPureV, Vector.getElem_toList]

/-- The Horner value `v₀ + 2·(v₁ + 2·(… + 2·init))` on values that may be missing. -/
def bits2numVal (vs : List (Option (ZMod p))) (init : Option (ZMod p)) : Option (ZMod p) :=
  vs.foldr (fun v acc ↦ oadd v (omul (some 2) acc)) init

/-- `bits2numVal` on assigned values is `bits2num`. -/
theorem bits2numVal_map_some (bs : List (ZMod p)) :
    bits2numVal (bs.map some) (some 0) = some (bits2num bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bits2numVal, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

section Prime

variable [Fact p.Prime]

/-- The low `w` bits of `x` make `x` again when `x < 2 ^ w`. -/
theorem bits2num_num2bitsLsbPure {w : ℕ} {x : ZMod p} (hx : x.val < 2 ^ w) :
    bits2num (num2bitsLsbPure w x) = x := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero, Nat.lt_one_iff, ZMod.val_eq_zero] at hx
    subst hx
    rfl
  | succ w ih =>
    have h2 : ((x.val / 2 : ℕ) : ZMod p).val < 2 ^ w := by
      rw [ZMod.val_natCast]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by rw [pow_succ] at hx; omega)
    have key := congrArg (fun n : ℕ ↦ (n : ZMod p)) (Nat.mod_add_div x.val 2)
    simp only [ZMod.natCast_zmod_val] at key
    show ((x.val % 2 : ℕ) : ZMod p) +
      2 * bits2num (num2bitsLsbPure w ((x.val / 2 : ℕ) : ZMod p)) = x
    rw [ih h2]
    push_cast at key ⊢
    linear_combination key

/-- Bits whose number fits below `p` are the bits of that number. -/
theorem num2bitsLsbPure_bits2num {bs : List (ZMod p)} (hb : ∀ b ∈ bs, b = 0 ∨ b = 1)
    (hp : 2 ^ bs.length ≤ p) :
    (bits2num bs).val < 2 ^ bs.length ∧ num2bitsLsbPure bs.length (bits2num bs) = bs := by
  induction bs with
  | nil => exact ⟨by simp [bits2num], rfl⟩
  | cons b bs ih =>
    obtain ⟨hlt, heq⟩ := ih (fun c hc ↦ hb c (.tail _ hc))
      (le_trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) hp)
    have hbv : b.val < 2 := by
      rcases hb b (.head _) with rfl | rfl
      · simp
      · rw [ZMod.val_one]; norm_num
    have hN : b.val + 2 * (bits2num bs).val < 2 ^ (bs.length + 1) := by rw [pow_succ]; omega
    have hsum : bits2num (b :: bs) = ((b.val + 2 * (bits2num bs).val : ℕ) : ZMod p) := by
      show b + 2 * bits2num bs = _
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (bits2num (b :: bs)).val = b.val + 2 * (bits2num bs).val := by
      rw [hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hN hp)]
    refine ⟨by rw [List.length_cons, hval]; exact hN, ?_⟩
    have h1 : (b.val + 2 * (bits2num bs).val) % 2 = b.val := by omega
    have h2 : (b.val + 2 * (bits2num bs).val) / 2 = (bits2num bs).val := by omega
    simp only [List.length_cons, num2bitsLsbPure, hval, h1, h2, ZMod.natCast_zmod_val, heq]

/-- A bit row is zero exactly when its slot holds a bit. -/
theorem omul_osub_self_eq_zero {y : Option (ZMod p)} :
    omul y (osub (some 1) y) = some 0 ↔ y = some 0 ∨ y = some 1 := by
  rcases y with _ | b
  · simp
  · simp only [osub_some, omul_some, Option.some.injEq, mul_eq_zero, sub_eq_zero]
    exact or_congr_right eq_comm

end Prime

/-! ### Values of the rows -/

/-- The builder with rows `cs` is the builder with no rows, with `cs` put in front. -/
theorem num2bits_eq_map (cs : Array ExprRef) :
    (ConstraintSystem.num2bits cs s w e : HashConsM p _) =
      (fun r ↦ (r.1, cs ++ r.2.1, r.2.2)) <$> ConstraintSystem.num2bits #[] s w e := by
  simp [ConstraintSystem.num2bits]

section Values

variable {Γ : VarStore p}

/-- The fold of `mkBits2num` has the Horner value of its bits. -/
theorem spec_bits2num_foldr {init : ExprRef} {vi : Option (ZMod p)} :
    ∀ {bits : List ExprRef} {vs : List (Option (ZMod p))} (σ : HashConsSt p),
      List.Forall₂ (HasVal Γ σ) bits vs → HasVal Γ σ init vi →
      MonotonicSpec (bits.foldrM (fun bit acc ↦ do mkAdd bit (← mkMul (← mkConstant 2) acc)) init) σ
        fun σ' r ↦ HasVal Γ σ' r (bits2numVal vs vi)
  | [], [], σ, .nil, hi => MonotonicSpec.pure hi
  | b :: bits, v :: vs, σ, .cons hb hbs, hi => by
    rw [List.foldrM_cons]
    refine MonotonicSpec.bind (spec_bits2num_foldr σ hbs hi) fun σ₁ acc hx₁ hacc ↦ ?_
    refine MonotonicSpec.bind (spec_mkConstant Γ 2 σ₁) fun σ₂ c hx₂ hc ↦ ?_
    refine MonotonicSpec.bind (spec_mkMul hc (by heap_mono)) fun σ₃ m hx₃ hm ↦ ?_
    exact spec_mkAdd (by heap_mono) hm

/-- num2bits' rows on bits `n, …, n + w - 1` for an input of value `ve`. -/
def num2bitsVals (Γ : VarStore p) (n w : ℕ) (ve : Option (ZMod p)) : List (Option (ZMod p)) :=
  (List.range w).map (fun i ↦ omul Γ[n + i]? (osub (some 1) Γ[n + i]?)) ++
    [if 2 ^ w ≤ p then osub (bits2numVal ((List.range w).map fun i ↦ Γ[n + i]?) (some 0)) ve
      else some 1]

/-- The values of the rows of `num2bits_impl` from the value of its input. -/
theorem spec_num2bits_impl (n w : ℕ) {e : ExprRef} {ve : Option (ZMod p)} (σ : HashConsSt p)
    (he : HasVal Γ σ e ve) :
    MonotonicSpec (num2bits_impl n w e) σ fun σ' res ↦
      res.2.2 = n + w ∧ List.Forall₂ (HasVal Γ σ') res.2.1.toList (num2bitsVals Γ n w ve) := by
  unfold num2bits_impl
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  refine MonotonicSpec.bind
    (R := fun σ' (res : Array ExprRef × Array ExprRef × ℕ) ↦ res.2.2 = n + w ∧
      List.Forall₂ (HasVal Γ σ') res.2.1.toList (num2bitsVals Γ n w ve))
    (Q := fun σ' (bits : Array ExprRef) ↦
      List.Forall₂ (fun r i ↦ HasVal Γ σ' r Γ[n + i]?) bits.toList (List.range w))
    (MonotonicSpec.map (MonotonicSpec.mapM (P := fun _ _ ↦ True)
      (R := fun σ' r idx ↦ HasVal Γ σ' r Γ[n + idx]?) (fun _ _ _ _ _ ↦ trivial)
      (fun _ _ _ _ hx h ↦ h.mono hx) (fun idx σ _ ↦ spec_mkVar Γ _ σ)
      (List.range w) σ fun _ _ ↦ trivial)) fun σ₁ bits hx₁ hbits ↦ ?_
  rw [Array.mapM_eq_mapM_toList]
  have hP : ∀ bit ∈ bits.toList, HasVal Γ σ₁ bit [Γ, σ₁|bit] := fun bit hbit ↦ by
    obtain ⟨_, h⟩ := forall₂_left_mem hbits bit hbit
    exact ⟨h.1, rfl⟩
  refine MonotonicSpec.bind (Q := fun σ' (rows : Array ExprRef) ↦
      List.Forall₂ (fun r bit ↦ HasVal Γ σ' r (omul [Γ, σ₁|bit] (osub (some 1) [Γ, σ₁|bit])))
        rows.toList bits.toList)
    (MonotonicSpec.map (MonotonicSpec.mapM (P := fun σ bit ↦ HasVal Γ σ bit [Γ, σ₁|bit])
      (R := fun σ' r bit ↦ HasVal Γ σ' r (omul [Γ, σ₁|bit] (osub (some 1) [Γ, σ₁|bit])))
      (fun _ _ _ hx h ↦ h.mono hx) (fun _ _ _ _ hx h ↦ h.mono hx) (fun bit σ hb ↦ ?_)
      bits.toList σ₁ hP))
    fun σ₂ rows hx₂ hrows ↦ ?_
  · refine MonotonicSpec.bind (spec_mkConstant Γ 1 σ) fun σa c hxa hc ↦ ?_
    refine MonotonicSpec.bind (spec_mkSub hc (by heap_mono)) fun σb s hxb hs ↦ ?_
    exact spec_mkMul (by heap_mono) hs
  -- the bit rows, in any heap past `σ₂`
  have hrows' : ∀ σ', MonotonicExt σ₂ σ' → List.Forall₂ (HasVal Γ σ') rows.toList
      ((List.range w).map fun i ↦ omul Γ[n + i]? (osub (some 1) Γ[n + i]?)) := fun σ' hx ↦
    List.forall₂_map_right_iff.mpr (forall₂_comp
      (T := fun r i ↦ HasVal Γ σ' r (omul Γ[n + i]? (osub (some 1) Γ[n + i]?)))
      (fun r bit i hr hbit ↦ by rw [← hbit.2]; exact hr.mono hx) hrows hbits)
  -- the value row
  split
  · rename_i hw
    have hbits₂ : List.Forall₂ (HasVal Γ σ₂) bits.toList ((List.range w).map fun i ↦ Γ[n + i]?) :=
      List.forall₂_map_right_iff.mpr (hbits.imp fun _ _ h ↦ h.mono hx₂)
    unfold mkBits2num
    simp only [← Array.foldrM_toList]
    refine MonotonicSpec.bind (Q := fun σ' vr ↦ HasVal Γ σ' vr
        (osub (bits2numVal ((List.range w).map fun i ↦ Γ[n + i]?) (some 0)) ve))
      (MonotonicSpec.bind (MonotonicSpec.bind (spec_mkConstant Γ 0 σ₂) fun σ₃ z hx₃ hz ↦
        spec_bits2num_foldr σ₃ (hbits₂.imp fun _ _ h ↦ h.mono hx₃) hz) fun σ₄ b2n hx₄ hb2n ↦
          spec_mkSub hb2n (by heap_mono)) fun σ₅ vr hx₅ hvr ↦ ?_
    refine MonotonicSpec.pure ⟨rfl, ?_⟩
    rw [Array.toList_push]
    simp only [num2bitsVals, if_pos hw]
    exact List.rel_append (hrows' σ₅ hx₅) (.cons hvr .nil)
  · rename_i hw
    refine MonotonicSpec.bind (spec_mkConstant Γ 1 σ₂) fun σ₅ vr hx₅ hvr ↦ ?_
    refine MonotonicSpec.pure ⟨rfl, ?_⟩
    rw [Array.toList_push]
    simp only [num2bitsVals, if_neg hw]
    exact List.rel_append (hrows' σ₅ hx₅) (.cons hvr .nil)

/-- The values of num2bits' rows from the value of its input. -/
theorem spec_num2bits (cs : Array ExprRef) (n w : ℕ) {e : ExprRef} {ve : Option (ZMod p)}
    (σ : HashConsSt p) (he : HasVal Γ σ e ve) :
    MonotonicSpec (num2bits cs n w e) σ fun σ' res ↦ res.2.2 = n + w ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (num2bitsVals Γ n w ve) := by
  unfold num2bits
  exact (spec_num2bits_impl n w σ he).bind fun _ res _ h ↦ .pure ⟨h.1, res.2.1, rfl, h.2⟩

end Values

/-- num2bits' row values are all zero exactly when the step's constraint holds and the slots hold
the bits. -/
theorem num2bitsVals_zero_iff [Fact p.Prime] {Γ : VarStore p} {n w : ℕ} {x : ZMod p} :
    (∀ v ∈ num2bitsVals Γ n w (some x), v = some 0) ↔
      (x.val < 2 ^ w ∧ 2 ^ w ≤ p) ∧
        ∀ i (hi : i < w), Γ[n + i]? = some (num2bitsLsbPureV w x)[i] := by
  simp only [num2bitsVals, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · intro h
    have hbit : ∀ i < w, Γ[n + i]? = some 0 ∨ Γ[n + i]? = some 1 := fun i hi ↦
      omul_osub_self_eq_zero.mp (h _ (.inl ⟨i, hi, rfl⟩))
    have hlast := h _ (.inr rfl)
    by_cases hw : 2 ^ w ≤ p
    swap
    · rw [if_neg hw] at hlast
      exact absurd (Option.some_inj.mp hlast) one_ne_zero
    rw [if_pos hw] at hlast
    have hΓ : ∀ i < w, Γ[n + i]? = some ((Γ[n + i]?).getD 0) := fun i hi ↦ by
      rcases hbit i hi with h | h <;> simp [h]
    set bs := (List.range w).map fun i ↦ (Γ[n + i]?).getD 0 with hbs
    have hmap : ((List.range w).map fun i ↦ Γ[n + i]?) = bs.map some := by
      rw [hbs, List.map_map]
      exact List.map_congr_left fun i hi ↦ hΓ i (List.mem_range.mp hi)
    rw [hmap, bits2numVal_map_some] at hlast
    obtain ⟨a, ha, hxa⟩ := osub_eq_zero.mp hlast
    have hx : bits2num bs = x := (Option.some_inj.mp ha).trans (Option.some_inj.mp hxa).symm
    have hlen : bs.length = w := by simp [hbs]
    have hb01 : ∀ b ∈ bs, b = 0 ∨ b = 1 := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      rcases hbit i (List.mem_range.mp hi) with h | h <;> simp [h]
    obtain ⟨hlt, heq⟩ := num2bitsLsbPure_bits2num hb01 (hlen ▸ hw)
    rw [hx, hlen] at hlt heq
    refine ⟨⟨hlt, hw⟩, fun i hi ↦ ?_⟩
    rw [hΓ i hi, getElem_num2bitsLsbPureV x hi]
    simp only [heq, hbs, List.getElem_map, List.getElem_range]
  · rintro ⟨⟨hx, hw⟩, hΓ⟩ v hv
    rcases hv with ⟨i, hi, rfl⟩ | rfl
    · rw [hΓ i hi, num2bitsLsbPureV_getElem]
      apply omul_osub_self_eq_zero.mpr
      rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i) with h | h <;> simp [h]
    · rw [if_pos hw]
      have hmap : ((List.range w).map fun i ↦ Γ[n + i]?) = (num2bitsLsbPure w x).map some := by
        apply List.ext_getElem (by simp [num2bitsLsbPure_length])
        intro i h1 _
        simp only [List.getElem_map, List.getElem_range]
        rw [hΓ i (by simpa using h1), getElem_num2bitsLsbPureV x (by simpa using h1)]
      rw [hmap, bits2numVal_map_some, bits2num_num2bitsLsbPure hx]
      simp

/-! ### Variables and the counter -/

/-- The rows of `num2bits_impl` read only variables of `S` when its input and slots do. -/
theorem spec_num2bits_impl_vars (n w : ℕ) {e : ExprRef} {S : Set ℕ} (σ : HashConsSt p)
    (he : VarsIn σ e S) (hn : ∀ i < w, n + i ∈ S) :
    MonotonicSpec (num2bits_impl n w e) σ fun σ' res ↦ ∀ c ∈ res.2.1, VarsIn σ' c S := by
  unfold num2bits_impl
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  refine MonotonicSpec.bind (Q := fun σ' (bits : Array ExprRef) ↦
      List.Forall₂ (fun r _ ↦ VarsIn σ' r S) bits.toList (List.range w))
    (MonotonicSpec.map (MonotonicSpec.mapM (P := fun _ i ↦ i < w) (R := fun σ' r _ ↦ VarsIn σ' r S)
      (fun _ _ _ _ h ↦ h) (fun _ _ _ _ hx h ↦ h.mono hx) (fun i σ hi ↦ spec_mkVar_vars (hn i hi) σ)
      (List.range w) σ fun i hi ↦ List.mem_range.mp hi)) fun σ₁ bits hx₁ hbits ↦ ?_
  rw [Array.mapM_eq_mapM_toList]
  have hbv : ∀ b ∈ bits.toList, VarsIn σ₁ b S := fun b hb ↦
    (forall₂_left_mem hbits b hb).choose_spec
  refine MonotonicSpec.bind (Q := fun σ' (rows : Array ExprRef) ↦
      List.Forall₂ (fun r _ ↦ VarsIn σ' r S) rows.toList bits.toList)
    (MonotonicSpec.map (MonotonicSpec.mapM (P := fun σ b ↦ VarsIn σ b S)
      (R := fun σ' r _ ↦ VarsIn σ' r S) (fun _ _ _ hx h ↦ h.mono hx) (fun _ _ _ _ hx h ↦ h.mono hx)
      (fun _ σ hb ↦ (spec_mkConstant_vars (S := S) 1 σ).bind fun _ _ _ hc ↦
        (spec_mkSub_vars hc (by heap_mono)).bind fun _ _ _ hd ↦ spec_mkMul_vars (by heap_mono) hd)
      bits.toList σ₁ hbv)) fun σ₂ rows hx₂ hrows ↦ ?_
  have hrowsv : ∀ σ', MonotonicExt σ₂ σ' → ∀ c ∈ rows, VarsIn σ' c S := fun σ' hx c hc ↦
    (forall₂_left_mem hrows c (Array.mem_def.mp hc)).choose_spec.mono hx
  split
  · unfold mkBits2num
    simp only [← Array.foldrM_toList]
    refine MonotonicSpec.bind (Q := fun σ' vr ↦ VarsIn σ' vr S)
      (((spec_mkConstant_vars (S := S) 0 σ₂).bind fun σ₃ z hx₃ hz ↦
        MonotonicSpec.foldrM (P := fun σ b ↦ VarsIn σ b S) (fun σ _ r ↦ VarsIn σ r S)
          (fun _ _ _ hx h ↦ h.mono hx)
          (fun _ _ _ σ _ _ ↦ (spec_mkConstant_vars (S := S) 2 σ).bind fun _ _ _ hc ↦
            (spec_mkMul_vars hc (by heap_mono)).bind fun _ _ _ hm ↦
              spec_mkAdd_vars (by heap_mono) hm)
          bits.toList z σ₃ (fun b hb ↦ ((hbv b hb).mono hx₂).mono hx₃) hz).bind
        fun _ _ _ hb2n ↦ spec_mkSub_vars hb2n (by heap_mono)) fun σ₅ vr hx₅ hvr ↦ ?_
    refine .pure fun c hc ↦ ?_
    rcases Array.mem_push.mp hc with hc | rfl
    · exact hrowsv σ₅ hx₅ c hc
    · exact hvr
  · refine (spec_mkConstant_vars (S := S) 1 σ₂).bind fun σ₅ vr hx₅ hvr ↦ .pure fun c hc ↦ ?_
    rcases Array.mem_push.mp hc with hc | rfl
    · exact hrowsv σ₅ hx₅ c hc
    · exact hvr

/-- num2bits' rows read only the variables of its input and slots `n` to `n + w - 1`. -/
theorem spec_num2bits_vars (cs : Array ExprRef) (n w : ℕ) {e : ExprRef} {S : Set ℕ}
    (σ : HashConsSt p) (he : VarsIn σ e S) (hn : ∀ i < w, n + i ∈ S) :
    MonotonicSpec (num2bits cs n w e) σ fun σ' res ↦
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold num2bits
  exact (spec_num2bits_impl_vars n w σ he hn).bind fun _ res _ h ↦ .pure ⟨res.2.1, rfl, h⟩

/-- `num2bits_impl` extends the heap and moves the counter by `w`, with no hypothesis. -/
theorem spec_num2bits_impl_numAlloc (n w : ℕ) (e : ExprRef) (σ : HashConsSt p) :
    MonotonicSpec (num2bits_impl n w e) σ fun _ res ↦ res.2.2 = n + w := by
  unfold num2bits_impl
  rw [Array.mapM_eq_mapM_toList]
  refine MonotonicSpec.bind (Q := fun _ _ ↦ True)
    (MonotonicSpec.map ((MonotonicSpec.mapM (P := fun _ _ ↦ True) (R := fun _ _ _ ↦ True)
      (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
      (fun _ _ _ ↦ MonotonicSpec.of_wellFormed wellFormed_mkVar) _ σ fun _ _ ↦ trivial).imp
      fun _ _ _ _ ↦ trivial)) fun σ₁ bits _ _ ↦ ?_
  rw [Array.mapM_eq_mapM_toList]
  refine MonotonicSpec.bind (Q := fun _ _ ↦ True)
    (MonotonicSpec.map ((MonotonicSpec.mapM (P := fun _ _ ↦ True) (R := fun _ _ _ ↦ True)
      (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)
      (fun _ _ _ ↦ (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
        (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦
          MonotonicSpec.of_wellFormed wellFormed_mkMul) _ σ₁ fun _ _ ↦ trivial).imp
      fun _ _ _ _ ↦ trivial)) fun σ₂ rows _ _ ↦ ?_
  split
  · unfold mkBits2num
    simp only [← Array.foldrM_toList]
    exact (((MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
      MonotonicSpec.foldrM (P := fun _ _ ↦ True) (fun _ _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
        (fun _ _ _ _ _ _ ↦ (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
          (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
            MonotonicSpec.of_wellFormed wellFormed_mkAdd) _ _ _ (fun _ _ ↦ trivial) trivial).bind
      fun _ _ _ _ ↦ MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ .pure rfl
  · exact (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ .pure rfl

/-- num2bits extends the heap and moves the counter by `w`, with no hypothesis. -/
theorem spec_num2bits_numAlloc (cs : Array ExprRef) (n w : ℕ) (e : ExprRef) (σ : HashConsSt p) :
    MonotonicSpec (num2bits cs n w e) σ fun _ res ↦ res.2.2 = n + w := by
  unfold num2bits
  exact (spec_num2bits_impl_numAlloc n w e σ).bind fun _ _ _ h ↦ .pure h

/-! ### The gate theorems -/

/-- If the operand has value `val e` and the rows hold then `(val e).val < 2 ^ w ≤ p` and the slots
from `s` hold its bits, which holds vacuously when `2 ^ w > p` gives the false row `1`. -/
theorem num2bits_sound [Fact p.Prime]
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s (.num2bits w e) val rows := by
  intro hop hrows
  have he := hop e (by simp [WitnessGenerator.gateArgs])
  obtain ⟨-, -, new, hnew, hvals⟩ := (spec_num2bits #[] s w σ he).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  have h0 := (forall₂_zero_iff hvals).mp fun r hr ↦ hrows r (Array.mem_def.mpr hr)
  obtain ⟨hc, hslots⟩ := num2bitsVals_zero_iff.mp h0
  refine ⟨hc, fun t ht ↦ ?_⟩
  simp only [Gate.numAllocStep] at ht
  simpa [outputOffset, stepOutputs] using hslots t ht

/-- If the operand has value `val e` with `(val e).val < 2 ^ w ≤ p` and the slots from `s` hold its
bits then the rows hold. -/
theorem num2bits_complete [Fact p.Prime]
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s (.num2bits w e) val rows := by
  intro hop hstep hslots
  have he := hop e (by simp [WitnessGenerator.gateArgs])
  obtain ⟨-, -, new, hnew, hvals⟩ := (spec_num2bits #[] s w σ he).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  rw [gateWitness_num2bits] at hslots
  have hΓ : ∀ i (hi : i < w), Γ[s + i]? = some (num2bitsLsbPureV w (val e))[i] := fun i hi ↦ by
    exact hslots i (by simpa using hi)
  intro c hc
  exact (forall₂_zero_iff hvals).mpr (num2bitsVals_zero_iff.mpr ⟨hstep, hΓ⟩) c
    (Array.mem_def.mp hc)

/-- extends the heap and takes `w` slots, and its rows read the operand and them. -/
theorem num2bits_valid
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.num2bits w e) ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.num2bits w e), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.num2bits w e)) ∨
            ∃ a ∈ WitnessGenerator.gateArgs (.num2bits w e), x ∈ ⦃a, σ⦄.varSet) := by
  obtain ⟨hx, hs⟩ := (spec_num2bits_numAlloc #[] s w e σ).of_run hrun
  refine ⟨hx, by simpa [gateSlots, num2bits.numAllocStep] using hs, fun hrefs ↦ ?_⟩
  have he : VarsIn σ e (GateVars σ s (.num2bits w e)) := varsIn_operand
    (by simp [WitnessGenerator.gateArgs]) (hrefs e (by simp [WitnessGenerator.gateArgs]))
  obtain ⟨-, new, hnew, hrows⟩ := (spec_num2bits_vars #[] s w σ he fun i hi ↦
    slot_mem_gateVars (by omega) (by simp [gateSlots, num2bits.numAllocStep]; omega)).of_run hrun
  simp only [Array.empty_append] at hnew
  subst hnew
  exact valid_of_varsIn hrows

/-- appends its rows to the rows it is given. -/
theorem num2bits_frame
    (hrun : (ConstraintSystem.num2bits #[] s w e).run σ = ((bits, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.num2bits cs s w e).run σ = ((bits, cs ++ rows, s'), σ') := by
  rw [num2bits_eq_map]
  simp only [HashConsM.run, StateT.run_map] at hrun ⊢
  rw [hrun]
  rfl

/-- From a cache that holds the operand's value, the witness generator writes the honest witness. -/
theorem num2bits_witness [Fact p.Prime] {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.num2bits w e), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.num2bitsUnsafe cache trace w e = trace ++ gateWitness (.num2bits w e) val := by
  simp only [WitnessGenerator.num2bitsUnsafe, gateWitness_num2bits,
    get!_of_getElem? (hc e (by simp [WitnessGenerator.gateArgs]))]

end Clap.SoundComplete
