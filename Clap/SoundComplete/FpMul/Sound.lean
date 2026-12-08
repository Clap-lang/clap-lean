import Clap.SoundComplete.FpMul.Rows
import Clap.SoundComplete.FpMul.Arith

/-! fpmul's rows, all zero, give its step and its outputs. -/

namespace Clap.SoundComplete

open EvalSt (limbsVal FpmulHolds)

variable {p : ℕ} {Γ : VarStore p}

/-! ### Polynomial rows -/

/-- `oadd` is present only on present values. -/
theorem isSome_oadd {x y : Option (ZMod p)} (h : (oadd x y).isSome) : x.isSome ∧ y.isSome := by
  cases x <;> cases y <;> simp_all

/-- `omul` is present only on present values. -/
theorem isSome_omul {x y : Option (ZMod p)} (h : (omul x y).isSome) : x.isSome ∧ y.isSome := by
  cases x <;> cases y <;> simp_all

/-- `polyVal`'s fold on present values sums `vᵢ·xⁱ` over its indices. -/
theorem foldr_polyVal_some {k : ℕ} (v : Fin k → ZMod p) (x : ZMod p) (l : List (Fin k)) :
    l.foldr (fun i acc ↦ oadd acc (omul (some (v i)) (some (x ^ i.val)))) (some 0) =
      some (l.map fun i ↦ v i * x ^ i.val).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    simp [add_comm]

/-- `polyVal` on present values is the sum `∑ vᵢ·xⁱ`. -/
theorem polyVal_some {k : ℕ} (v : Fin k → ZMod p) (x : ZMod p) :
    polyVal (fun i ↦ some (v i)) x = some (∑ i, v i * x ^ (i : ℕ)) := by
  rw [polyVal, foldr_polyVal_some, Fin.sum_univ_def]

/-- `polyVal` on the values of `u` is the sum `∑ uᵢ·xⁱ`. -/
theorem polyVal_of_some {k : ℕ} {v : Fin k → Option (ZMod p)} {u : Fin k → ZMod p}
    (h : ∀ i, v i = some (u i)) (x : ZMod p) : polyVal v x = some (∑ i, u i * x ^ (i : ℕ)) := by
  rw [show v = fun i ↦ some (u i) from funext h, polyVal_some]

/-- A present `polyVal` has present coefficients. -/
theorem polyVal_isSome {k : ℕ} {v : Fin k → Option (ZMod p)} {x : ZMod p}
    (h : (polyVal v x).isSome) : ∀ i, (v i).isSome := by
  have key : ∀ l : List (Fin k),
      (l.foldr (fun i acc ↦ oadd acc (omul (v i) (some (x ^ i.val)))) (some 0)).isSome →
        ∀ i ∈ l, (v i).isSome := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hl i hi
      rw [List.foldr_cons] at hl
      obtain ⟨hl₁, hl₂⟩ := isSome_oadd hl
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (isSome_omul hl₂).1
      · exact ih hl₁ i hi
  exact fun i ↦ key (List.finRange k) h i (List.mem_finRange i)

/-- polyMult's rows all zero give a present `ab` with `a(x)·b(x) = ab(x)` at each point. -/
theorem polyVals_zero {n k : ℕ} (hk : 0 < k) {a b : Fin k → ZMod p}
    (h : ∀ v ∈ polyVals Γ n (fun i ↦ some (a i)) (fun i ↦ some (b i)), v = some 0) :
    ∃ ab : Fin (2 * k - 1) → ZMod p, (∀ j : Fin (2 * k - 1), Γ[n + j]? = some (ab j)) ∧
      ∀ x < 2 * k - 1, (∑ i, a i * (x : ZMod p) ^ (i : ℕ)) *
        (∑ i, b i * (x : ZMod p) ^ (i : ℕ)) = ∑ j, ab j * (x : ZMod p) ^ (j : ℕ) := by
  simp only [polyVals, List.forall_mem_map, List.mem_range] at h
  have hsome : ∀ j : Fin (2 * k - 1), ∃ y, Γ[n + j]? = some y := by
    obtain ⟨y, -, hy⟩ := osub_eq_zero.mp (h 0 (by omega))
    exact fun j ↦ Option.isSome_iff_exists.mp
      (polyVal_isSome (Option.isSome_iff_exists.mpr ⟨y, hy⟩) j)
  choose ab hab using hsome
  refine ⟨ab, hab, fun x hx ↦ ?_⟩
  have hx' := h x hx
  simp only [polyVal_some, polyVal_of_some hab, omul_some, osub_some, Option.some.injEq] at hx'
  exact sub_eq_zero.mp hx'

/-- inner's rows all zero give a present `t` with `t(x) = ab(x) - (p'(x)·q(x) + r(x))` at each
point. -/
theorem innerVals_zero {nt k : ℕ} (hk : 0 < k) {vab : Fin (2 * k - 1) → Option (ZMod p)}
    {vp vq vr : Fin k → Option (ZMod p)} {ab : Fin (2 * k - 1) → ZMod p}
    {p' q r : Fin k → ZMod p} (hab : ∀ j, vab j = some (ab j)) (hp : ∀ i, vp i = some (p' i))
    (hq : ∀ i, vq i = some (q i)) (hr : ∀ i, vr i = some (r i))
    (h : ∀ v ∈ ((List.range (2 * k - 1)).map
      (innerVal vab (fun i ↦ Γ[nt + i]?) vp vq vr)).reverse, v = some 0) :
    ∃ t : ℕ → ZMod p, (∀ j < 2 * k - 1, Γ[nt + j]? = some (t j)) ∧ ∀ x < 2 * k - 1,
      ∑ j : Fin (2 * k - 1), t j * (x : ZMod p) ^ (j : ℕ) = ∑ j, ab j * (x : ZMod p) ^ (j : ℕ) -
        ((∑ i, p' i * (x : ZMod p) ^ (i : ℕ)) * (∑ i, q i * (x : ZMod p) ^ (i : ℕ)) +
          ∑ i, r i * (x : ZMod p) ^ (i : ℕ)) := by
  simp only [List.mem_reverse, List.forall_mem_map, List.mem_range] at h
  have hsome : ∀ j : Fin (2 * k - 1), (Γ[nt + j]?).isSome := by
    obtain ⟨y, hy, -⟩ := osub_eq_zero.mp (h 0 (by omega))
    exact polyVal_isSome (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
  have ht : ∀ j < 2 * k - 1, Γ[nt + j]? = some ((Γ[nt + j]?).getD 0) := fun j hj ↦ by
    have := hsome ⟨j, hj⟩
    revert this
    cases Γ[nt + j]? <;> simp
  refine ⟨fun j ↦ (Γ[nt + j]?).getD 0, ht, fun x hx ↦ ?_⟩
  have hx' := h x hx
  simp only [innerVal, polyVal_of_some hab, polyVal_of_some hp, polyVal_of_some hq,
    polyVal_of_some hr, polyVal_of_some (fun j : Fin (2 * k - 1) ↦ ht j j.isLt), omul_some,
    oadd_some, osub_some, Option.some.injEq] at hx'
  exact sub_eq_zero.mp hx'

/-! ### Carry and comparison rows -/

/-- isZero's rows all zero on the input `0` set its flag to `1`. -/
theorem isZeroVals_zero_one {m : ℕ} (h : ∀ v ∈ isZeroVals Γ m (some 0), v = some 0) :
    Γ[m + 1]? = some 1 := by
  have h1 := h _ List.mem_cons_self
  rcases hi : Γ[m]? with _ | i <;> rcases ho : Γ[m + 1]? with _ | o <;>
    simp [hi, ho] at h1 ⊢
  exact (sub_eq_zero.mp h1).symm

/-- Carry rows all zero give the rows of each carry step all zero. -/
theorem carryRowsVals_zero {nc w n : ℕ} {tv : ℕ → Option (ZMod p)} :
    ∀ {m : ℕ} {is : List (Fin (n - 1))}, (∀ v ∈ carryRowsVals Γ nc w n tv m is, v = some 0) →
      ∀ i ∈ is, ∃ m', ∀ v ∈ carryStepVals Γ nc w n tv i m', v = some 0
  | _, [], _, _, hi => absurd hi List.not_mem_nil
  | _, j :: is, h, i, hi => by
    simp only [carryRowsVals, List.mem_append, or_imp, forall_and] at h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, h.2⟩
    · exact carryRowsVals_zero h.1 i hi

/-- check_lt's rows are never empty. -/
theorem ltVals_ne_nil (w : ℕ) : ∀ {k : ℕ} (nl s : ℕ) (L : Option (ZMod p))
    (va vb : Fin k → Option (ZMod p)), ltVals Γ w nl s L va vb ≠ []
  | 0, _, _, _, _, _ => by simp [ltVals]
  | _ + 1, _, _, _, _, _ => by simp [ltVals]

/-- fpmul's rows are never empty. -/
theorem fpMulVals_ne_nil (Γ : VarStore p) (n w k : ℕ) (va vb vp : Fin k → Option (ZMod p)) :
    fpMulVals Γ n w k va vb vp ≠ [] := by
  simp only [fpMulVals]
  exact List.append_ne_nil_of_right_ne_nil _ (ltVals_ne_nil w _ _ _ _ _)

section Facts

variable [Fact p.Prime]

/-- A range check's rows are all zero only on a present value below `2 ^ w`. -/
theorem num2bitsVals_zero_some {m w : ℕ} {x : Option (ZMod p)}
    (h : ∀ v ∈ num2bitsVals Γ m w x, v = some 0) : ∃ y, x = some y ∧ y.val < 2 ^ w := by
  rcases x with _ | y
  · have hlast := h _ (List.mem_append_right _ (List.mem_singleton_self _))
    split_ifs at hlast <;> simp at hlast
  · exact ⟨y, rfl, (num2bitsVals_zero_iff.mp h).1.1⟩

/-- Range checks whose rows are all zero hold present values below `2 ^ w`. -/
theorem rcVals_zero {n w : ℕ} :
    ∀ {vs : List (Option (ZMod p))}, (∀ v ∈ rcVals Γ n w vs, v = some 0) →
      ∀ x ∈ vs, ∃ y, x = some y ∧ y.val < 2 ^ w
  | [], _, _, hx => absurd hx List.not_mem_nil
  | v :: vs, h, x, hx => by
    simp only [rcVals, List.mem_append] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact num2bitsVals_zero_some fun u hu ↦ h u (.inr hu)
    · exact rcVals_zero (fun u hu ↦ h u (.inl hu)) x hx

/-- Range checks on the values of a function whose rows are all zero hold present values below
`2 ^ w`. -/
theorem rcVals_ofFn_zero {n w k : ℕ} {v : Fin k → Option (ZMod p)}
    (h : ∀ x ∈ rcVals Γ n w (List.ofFn v), x = some 0) :
    ∀ i, ∃ y, v i = some y ∧ y.val < 2 ^ w :=
  fun i ↦ rcVals_zero h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- A carry step's rows all zero give its equation and its range on present carries. -/
theorem carryStepVals_zero {nc w n i m : ℕ} {tv : ℕ → Option (ZMod p)} {t : ℕ → ZMod p}
    (ht : tv i = some (t i)) (h : ∀ v ∈ carryStepVals Γ nc w n tv i m, v = some 0) :
    (if i = 0 then t i else t i + (Γ[nc + (i - 1)]?).getD 0) = 2 ^ w * (Γ[nc + i]?).getD 0 ∧
      ((Γ[nc + i]?).getD 0 + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2) := by
  simp only [carryStepVals, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨hrow, hrc⟩ := h
  obtain ⟨y, hy, hlt⟩ := num2bitsVals_zero_some hrc
  obtain ⟨a, ha, hb⟩ := osub_eq_zero.mp hrow
  rcases hci : Γ[nc + i]? with _ | ci
  · simp [hci] at hy
  simp only [hci, oadd_some, omul_some, Option.some.injEq] at hy hb
  simp only [Option.getD_some]
  subst hy
  refine ⟨?_, hlt⟩
  rw [hb]
  split_ifs at ha ⊢ with hi0
  · rw [ht] at ha
    exact Option.some.inj ha
  · rcases hcp : Γ[nc + (i - 1)]? with _ | cp
    · simp [hcp] at ha
    · simp only [hcp, ht, oadd_some, Option.some.injEq] at ha
      simpa using ha

/-- check_carry_zero's rows all zero give the carry equations, their ranges and the
overflow. -/
theorem carryVals_zero {nc w n : ℕ} {tv : ℕ → Option (ZMod p)} {t : ℕ → ZMod p} (hn : 0 < n)
    (ht : ∀ j < n, tv j = some (t j)) (h : ∀ v ∈ carryVals Γ nc w n tv, v = some 0) :
    ∃ c : ℕ → ZMod p,
      (∀ i < n - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i) ∧
      (∀ i < n - 1, (c i + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2)) ∧
      t (n - 1) + (if n = 1 then 0 else c (n - 2)) = 0 := by
  rw [carryVals, if_neg (by omega)] at h
  simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at h
  obtain ⟨hrows, hovf⟩ := h
  have hstep : ∀ i < n - 1,
      (if i = 0 then t i else t i + (Γ[nc + (i - 1)]?).getD 0) = 2 ^ w * (Γ[nc + i]?).getD 0 ∧
        ((Γ[nc + i]?).getD 0 + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2) :=
    fun i hi ↦ by
      obtain ⟨m, hm⟩ := carryRowsVals_zero hrows ⟨i, hi⟩ (List.mem_finRange _)
      exact carryStepVals_zero (ht i (by omega)) hm
  refine ⟨fun j ↦ (Γ[nc + j]?).getD 0, fun i hi ↦ (hstep i hi).1, fun i hi ↦ (hstep i hi).2, ?_⟩
  rw [ht (n - 1) (by omega)] at hovf
  split_ifs at hovf ⊢ with hn1
  · simpa using hovf
  · rcases hc : Γ[nc + (n - 2)]? with _ | cv
    · simp [hc] at hovf
    · simpa [hc] using hovf

/-- check_lt's rows all zero from the flag `0` force `R < P` on limbs below `2 ^ w`. -/
theorem ltVals_zero_lt {w : ℕ} (hp : 2 ^ (w + 1) ≤ p) :
    ∀ {k nl s : ℕ} {va vb : Fin k → Option (ZMod p)} {r p' : Fin k → ZMod p},
      (∀ i, va i = some (r i)) → (∀ i, vb i = some (p' i)) → (∀ i, (r i).val < 2 ^ w) →
      (∀ i, (p' i).val < 2 ^ w) → (∀ v ∈ ltVals Γ w nl s (some 0) va vb, v = some 0) →
      limbsSum w r < limbsSum w p'
  | 0, _, _, _, _, _, _, _, _, _, _, h => by
    have := h _ (List.mem_singleton_self _)
    simp at this
  | k + 1, nl, s, va, vb, r, p', hva, hvb, hr, hp', h => by
    simp only [ltVals, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at h
    obtain ⟨⟨⟨hnb, hiz⟩, hflag⟩, hrest⟩ := h
    simp only [hva, hvb, limbInput, osub_some, oadd_some, omul_some, sub_zero, one_mul] at hnb hiz
    obtain ⟨y, hy, hlt⟩ := num2bitsVals_zero_some hnb
    obtain rfl := Option.some.inj hy
    have hle := val_le_of_sub_add_lt hp (hr _) hlt
    rw [limbsSum_castSucc, limbsSum_castSucc]
    by_cases heq : r (Fin.last k) = p' (Fin.last k)
    · rw [heq, sub_self] at hiz
      have ho := isZeroVals_zero_one hiz
      simp only [nextFlag, orVal, ho, osub_some, oadd_some, omul_some, sub_self, add_zero,
        mul_zero] at hflag
      obtain ⟨a, hs, ha⟩ := osub_eq_zero.mp hflag
      obtain rfl := Option.some.inj ha
      rw [hs] at hrest
      have ih := ltVals_zero_lt hp (fun i ↦ hva i.castSucc) (fun i ↦ hvb i.castSucc)
        (fun i ↦ hr i.castSucc) (fun i ↦ hp' i.castSucc) hrest
      rw [heq]
      omega
    · have hlt' : (r (Fin.last k)).val < (p' (Fin.last k)).val :=
        lt_of_le_of_ne hle fun h ↦ heq (ZMod.val_injective p h)
      have htail := limbsSum_lt (fun i ↦ r i.castSucc) fun i ↦ hr i.castSucc
      have hmul := Nat.mul_le_mul_right ((2 ^ w) ^ k) (Nat.succ_le_of_lt hlt')
      rw [Nat.succ_mul] at hmul
      omega

/-- fpmul's rows on present limbs, all zero under the field bound, give the step and the
outputs. -/
theorem fpMulVals_sound {n w k : ℕ} {av bv pv : Vector (ZMod p) k}
    (hw : 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p)
    (h : ∀ v ∈ fpMulVals Γ n w k (fun i ↦ some av[i]) (fun i ↦ some bv[i]) (fun i ↦ some pv[i]),
      v = some 0) :
    FpmulHolds w k av bv pv ∧ ∀ t (ht : t < k),
      Γ[n + (3 * (k * w) + (2 * k - 1) + (k + k * w)) + t]? =
        some (EvalSt.fpMulPureV w k av bv pv)[t] := by
  simp only [fpMulVals, List.mem_append, or_imp, forall_and] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hp⟩, hab⟩, hq⟩, hr⟩, hin⟩, hc⟩, hlt⟩ := h
  have hw1 : 2 ^ (w + 1) ≤ p := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hw
  have hkp : 2 * k - 1 ≤ p := (Nat.le_pow_clog (by norm_num) _).trans
    ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hw)
  have hrange : ∀ (u : Vector (ZMod p) k) {m : ℕ},
      (∀ x ∈ rcVals Γ m w (List.ofFn fun i : Fin k ↦ some u[i]), x = some 0) →
        ∀ i : Fin k, u[i].val < 2 ^ w := fun u m hu i ↦ by
    obtain ⟨y, hy, hlt⟩ := rcVals_ofFn_zero hu i
    rwa [Option.some.inj hy]
  have har := hrange av ha
  have hbr := hrange bv hb
  have hpr := hrange pv hp
  choose q hq using rcVals_ofFn_zero hq
  choose r hr using rcVals_ofFn_zero hr
  have hRP := ltVals_zero_lt hw1 (fun i ↦ (hr i).1) (fun i ↦ rfl) (fun i ↦ (hr i).2) hpr hlt
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp [limbsSum] at hRP
  obtain ⟨ab, hab', habx⟩ := polyVals_zero hk hab
  obtain ⟨t, ht, htx⟩ :=
    innerVals_zero hk hab' (fun i ↦ rfl) (fun i ↦ (hq i).1) (fun i ↦ (hr i).1) hin
  obtain ⟨c, heq, hrc, hbase⟩ := carryVals_zero (by omega) ht hc
  have hmul := mul_eq_of_rows hw (fun i ↦ av[i]) (fun i ↦ bv[i]) (fun i ↦ pv[i]) q r t har hbr
    hpr (fun i ↦ (hq i).2) (fun i ↦ (hr i).2)
    (coeff_identity hkp _ _ _ _ _ ab (fun j ↦ t j) habx htx)
    (carry_sum_eq_zero (by omega) hw t c heq hrc hbase)
  have hQ := limbsSum_lt q fun i ↦ (hq i).2
  have hR : limbsVal w av * limbsVal w bv % limbsVal w pv = limbsSum w r := by
    change limbsSum w (fun i ↦ av[i]) * limbsSum w (fun i ↦ bv[i]) %
      limbsSum w (fun i ↦ pv[i]) = _
    rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRP]
  refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, lt_of_le_of_lt (Nat.zero_le _) hRP, ?_,
    hw⟩, fun j hj ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp hx
    exact har ⟨i, hi⟩
  · obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp hx
    exact hbr ⟨i, hi⟩
  · obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp hx
    exact hpr ⟨i, hi⟩
  · change limbsSum w (fun i ↦ av[i]) * limbsSum w (fun i ↦ bv[i]) <
      limbsSum w (fun i ↦ pv[i]) * (2 ^ w) ^ k
    have := Nat.mul_le_mul_left (limbsSum w fun i ↦ pv[i]) (Nat.succ_le_of_lt hQ)
    rw [Nat.mul_succ] at this
    rw [hmul]
    omega
  · have hrj : Γ[n + 3 * (k * w) + (2 * k - 1) + k + k * w + j]? = some (r ⟨j, hj⟩) :=
      (hr ⟨j, hj⟩).1
    rw [show n + (3 * (k * w) + (2 * k - 1) + (k + k * w)) + j =
      n + 3 * (k * w) + (2 * k - 1) + k + k * w + j by omega, hrj]
    have hout : EvalSt.fpMulPureV w k av bv pv = natToLimbsV p w k (limbsSum w r) := by
      rw [← hR]
      rfl
    rw [hout]
    exact congrArg some (natToLimbsV_limbsSum r (fun i ↦ (hr i).2) ⟨j, hj⟩).symm

end Facts

end Clap.SoundComplete
