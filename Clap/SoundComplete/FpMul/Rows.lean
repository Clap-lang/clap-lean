import Clap.SoundComplete.Gates.Num2bits
import Clap.SoundComplete.Gates.IsZero

/-! The rows of fpmul's builder and the values they take. -/

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ}

/-- The builder with rows `cs` is the builder with no rows, with `cs` put in front. -/
theorem fpMul_eq_map {s w k : ℕ} {a b p' : Vector ExprRef k} (cs : Array ExprRef) :
    (ConstraintSystem.fpMul cs s w k a b p' : HashConsM p _) =
      (fun r ↦ (r.1, cs ++ r.2.1, r.2.2)) <$> ConstraintSystem.fpMul #[] s w k a b p' := by
  simp only [ConstraintSystem.fpMul, map_bind]
  congr 1
  funext x
  split <;> simp

/-! ### Values of the rows -/

section Values

variable {Γ : VarStore p}

/-- `allocUnchecked` makes the variables `n, …, n + m - 1`. -/
theorem spec_allocUnchecked (Γ : VarStore p) (n m : ℕ) (σ : HashConsSt p) :
    MonotonicSpec (allocUnchecked (p := p) n m) σ fun σ' res ↦
      res.2 = n + m ∧ ∀ i : Fin m, HasVal Γ σ' res.1[i] Γ[n + i]? := by
  unfold allocUnchecked
  exact (MonotonicSpec.ofFnM (R := fun σ' r i ↦ HasVal Γ σ' r Γ[n + i]?)
    (fun _ _ _ _ hx h ↦ h.mono hx) _ (fun i σ ↦ spec_mkVar Γ _ σ) σ).bind
    fun _ _ _ h ↦ .pure ⟨rfl, h⟩

/-- The rows of range checks of width `w` on values `vs`, with bits from `n`, last value first. -/
def rcVals (Γ : VarStore p) (n w : ℕ) : List (Option (ZMod p)) → List (Option (ZMod p))
  | [] => []
  | v :: vs => rcVals Γ n w vs ++ num2bitsVals Γ (n + vs.length * w) w v

/-- Values given by a function are the values of the refs. -/
theorem map_eval_eq_ofFn {k : ℕ} {σ : HashConsSt p} {vec : Vector ExprRef k}
    {v : Fin k → Option (ZMod p)} (hv : ∀ i : Fin k, HasVal Γ σ vec[i] (v i)) :
    vec.toList.map ([Γ, σ|·]) = List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn]
  exact (hv ⟨i, by simpa using h₁⟩).2

/-- `rangeCheckVec` puts a range check on each value, the last one first. -/
theorem spec_rangeCheckVec {k : ℕ} (cs : Array ExprRef) (n w : ℕ) (vec : Vector ExprRef k)
    {v : Fin k → Option (ZMod p)} (σ : HashConsSt p) (hv : ∀ i : Fin k, HasVal Γ σ vec[i] (v i)) :
    MonotonicSpec (rangeCheckVec cs n w vec) σ fun σ' res ↦ res.2 = n + k * w ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (rcVals Γ n w (List.ofFn v)) := by
  rw [← map_eval_eq_ofFn hv]
  unfold rangeCheckVec
  have hlt : ∀ e ∈ vec.toList, e < σ.size := fun e he ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact (hv ⟨i, by simpa using hi⟩).1
  rw [← Vector.foldrM_toList]
  refine (MonotonicSpec.foldrM (P := fun σ' e ↦ HasVal Γ σ' e [Γ, σ|e])
    (fun σ' (xs : List ExprRef) (res : Array ExprRef × ℕ) ↦ res.2 = n + xs.length * w ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (rcVals Γ n w (xs.map ([Γ, σ|·]))))
    (fun _ _ _ hx h ↦ h.mono hx) (fun e xs res σ₁ he hres ↦ ?_) vec.toList (cs, n) σ
    (fun e he ↦ ⟨hlt e he, rfl⟩) ⟨by simp, #[], by simp, .nil⟩).imp
    fun _ _ _ h ↦ ⟨by simpa using h.1, h.2⟩
  · rcases res with ⟨cs₁, n₁⟩
    obtain ⟨hn₁, new, hcs₁, hnew⟩ := hres
    simp only at hn₁ hcs₁
    refine (spec_num2bits cs₁ n₁ w σ₁ he).bind fun σ₂ res hx₂ h ↦ ?_
    rcases res with ⟨_, cs₂, n₂⟩
    obtain ⟨hn₂, new₂, hcs₂, hnew₂⟩ := h
    simp only at hn₂ hcs₂
    refine .pure ⟨by simp [hn₂, hn₁]; ring, new ++ new₂, by simp [hcs₂, hcs₁], ?_⟩
    simp only [List.map_cons, rcVals, Array.toList_append, List.length_map]
    rw [← hn₁]
    exact List.rel_append (hnew.imp fun _ _ h ↦ h.mono hx₂) hnew₂

/-- `rangeCheckInputs` range-checks `a`, then `b`, then `p'`. -/
theorem spec_rangeCheckInputs {k : ℕ} (cs : Array ExprRef) (n w : ℕ) (a b p' : Vector ExprRef k)
    {va vb vp : Fin k → Option (ZMod p)} (σ : HashConsSt p)
    (ha : ∀ i : Fin k, HasVal Γ σ a[i] (va i)) (hb : ∀ i : Fin k, HasVal Γ σ b[i] (vb i))
    (hp : ∀ i : Fin k, HasVal Γ σ p'[i] (vp i)) :
    MonotonicSpec (rangeCheckInputs cs n w a b p') σ fun σ' res ↦ res.2 = n + 3 * (k * w) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ List.Forall₂ (HasVal Γ σ') new.toList
        (rcVals Γ n w (List.ofFn va) ++ rcVals Γ (n + k * w) w (List.ofFn vb) ++
          rcVals Γ (n + 2 * (k * w)) w (List.ofFn vp)) := by
  unfold rangeCheckInputs
  refine (spec_rangeCheckVec cs n w a σ ha).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨cs₁, n₁⟩
  obtain ⟨hn₁, new₁, hcs₁, hv₁⟩ := h₁
  simp only at hn₁ hcs₁
  refine (spec_rangeCheckVec cs₁ n₁ w b σ₁ fun i ↦ (hb i).mono hx₁).bind fun σ₂ r₂ hx₂ h₂ ↦ ?_
  rcases r₂ with ⟨cs₂, n₂⟩
  obtain ⟨hn₂, new₂, hcs₂, hv₂⟩ := h₂
  simp only at hn₂ hcs₂
  refine (spec_rangeCheckVec cs₂ n₂ w p' σ₂ fun i ↦ (hp i).mono (hx₁.trans hx₂)).bind
    fun σ₃ r₃ hx₃ h₃ ↦ ?_
  rcases r₃ with ⟨cs₃, n₃⟩
  obtain ⟨hn₃, new₃, hcs₃, hv₃⟩ := h₃
  simp only at hn₃ hcs₃
  refine .pure ⟨by rw [hn₃, hn₂, hn₁]; ring, new₁ ++ new₂ ++ new₃,
    by rw [hcs₃, hcs₂, hcs₁]; simp [Array.append_assoc], ?_⟩
  simp only [Array.toList_append]
  subst hn₁ hn₂
  rw [show n + k * w + k * w = n + 2 * (k * w) by ring] at hv₃
  exact List.rel_append (List.rel_append
    ((hv₁.imp fun _ _ h ↦ h.mono hx₂).imp fun _ _ h ↦ h.mono hx₃)
    (hv₂.imp fun _ _ h ↦ h.mono hx₃)) hv₃

/-- `allocRangeChecked` makes `k` variables from `n` and range-checks them. -/
theorem spec_allocRangeChecked (Γ : VarStore p) (cs : Array ExprRef) (n k w : ℕ)
    (σ : HashConsSt p) :
    MonotonicSpec (allocRangeChecked cs n k w) σ fun σ' res ↦ res.2.2 = n + k + k * w ∧
      (∀ i : Fin k, HasVal Γ σ' res.1[i] Γ[n + i]?) ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ List.Forall₂ (HasVal Γ σ') new.toList
        (rcVals Γ (n + k) w (List.ofFn fun i : Fin k ↦ Γ[n + i]?)) := by
  unfold allocRangeChecked
  refine (spec_allocUnchecked Γ n k σ).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨v, n₁⟩
  obtain ⟨hn₁, hv⟩ := h₁
  simp only at hn₁ hv
  subst hn₁
  refine (spec_rangeCheckVec cs (n + k) w v σ₁ hv).bind fun σ₂ r₂ hx₂ h₂ ↦ ?_
  rcases r₂ with ⟨cs₂, n₂⟩
  obtain ⟨hn₂, new, hcs₂, hv₂⟩ := h₂
  exact .pure ⟨hn₂, fun i ↦ (hv i).mono hx₂, new, hcs₂, hv₂⟩

/-- The value `∑ vᵢ·xⁱ` of a polynomial whose coefficients may be missing, summed as `evalPoly`
does. -/
def polyVal {k : ℕ} (v : Fin k → Option (ZMod p)) (x : ZMod p) : Option (ZMod p) :=
  (List.finRange k).foldr (fun i acc ↦ oadd acc (omul (v i) (some (x ^ i.val)))) (some 0)

/-- `evalPoly` evaluates the polynomial with the coefficients' values. -/
theorem spec_evalPoly {k : ℕ} (coeffs : Vector ExprRef k) {v : Fin k → Option (ZMod p)}
    (x : ZMod p) (σ : HashConsSt p) (hc : ∀ i : Fin k, HasVal Γ σ coeffs[i] (v i)) :
    MonotonicSpec (evalPoly coeffs x) σ fun σ' r ↦ HasVal Γ σ' r (polyVal v x) := by
  unfold evalPoly
  refine (spec_mkConstant Γ 0 σ).bind fun σ₁ z hx₁ hz ↦ ?_
  exact MonotonicSpec.foldrM (P := fun σ' i ↦ HasVal Γ σ' coeffs[i] (v i))
    (fun σ' (is : List (Fin k)) r ↦ HasVal Γ σ' r
      (is.foldr (fun i acc ↦ oadd acc (omul (v i) (some (x ^ i.val)))) (some 0)))
    (fun _ _ _ hx h ↦ h.mono hx)
    (fun i is acc σ₂ hi hacc ↦ (spec_mkConstant Γ _ σ₂).bind fun σ₃ c hx₃ hc ↦
      (spec_mkMul (by heap_mono) hc).bind fun σ₄ t hx₄ ht ↦ spec_mkAdd (by heap_mono) ht)
    _ z σ₁ (fun i _ ↦ (hc i).mono hx₁) hz

/-- polyMult's rows on `ab = n, …, n + 2k - 2` for limbs of values `va` and `vb`. -/
def polyVals (Γ : VarStore p) (n : ℕ) {k : ℕ} (va vb : Fin k → Option (ZMod p)) :
    List (Option (ZMod p)) :=
  (List.range (2 * k - 1)).map fun x : ℕ ↦
    osub (omul (polyVal va x) (polyVal vb x)) (polyVal (fun i : Fin (2 * k - 1) ↦ Γ[n + i]?) x)

/-- `polyMult` makes `ab` and its rows `a(x)·b(x) - ab(x)` at `x = 0, …, 2k - 2`. -/
theorem spec_polyMult {k : ℕ} (cs : Array ExprRef) (n : ℕ) (a b : Vector ExprRef k)
    {va vb : Fin k → Option (ZMod p)} (σ : HashConsSt p)
    (ha : ∀ i : Fin k, HasVal Γ σ a[i] (va i)) (hb : ∀ i : Fin k, HasVal Γ σ b[i] (vb i)) :
    MonotonicSpec (polyMult cs n a b) σ fun σ' res ↦ res.2.2 = n + (2 * k - 1) ∧
      (∀ i : Fin (2 * k - 1), HasVal Γ σ' res.1[i] Γ[n + i]?) ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (polyVals Γ n va vb) := by
  unfold polyMult assertPolyEqProd
  refine (spec_allocUnchecked Γ n (2 * k - 1) σ).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨ab, n₁⟩
  obtain ⟨hn₁, hab⟩ := h₁
  simp only at hn₁ hab
  subst hn₁
  dsimp only
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  refine MonotonicSpec.bind (Q := fun σ' (rows : Array ExprRef) ↦
      (∀ i : Fin k, HasVal Γ σ' a[i] (va i)) ∧ (∀ i : Fin k, HasVal Γ σ' b[i] (vb i)) ∧
      (∀ i : Fin (2 * k - 1), HasVal Γ σ' ab[i] Γ[n + i]?) ∧
      List.Forall₂ (fun r (x : ℕ) ↦ HasVal Γ σ' r (osub (omul (polyVal va x) (polyVal vb x))
        (polyVal (fun i : Fin (2 * k - 1) ↦ Γ[n + i]?) x))) rows.toList (List.range (2 * k - 1)))
    ((MonotonicSpec.map (MonotonicSpec.mapM
      (P := fun σ' (_ : ℕ) ↦ (∀ i : Fin k, HasVal Γ σ' a[i] (va i)) ∧
        (∀ i : Fin k, HasVal Γ σ' b[i] (vb i)) ∧ ∀ i : Fin (2 * k - 1), HasVal Γ σ' ab[i] Γ[n + i]?)
      (R := fun σ' r (x : ℕ) ↦ HasVal Γ σ' r (osub (omul (polyVal va x) (polyVal vb x))
        (polyVal (fun i : Fin (2 * k - 1) ↦ Γ[n + i]?) x)))
      (fun _ _ _ hx h ↦ ⟨fun i ↦ (h.1 i).mono hx, fun i ↦ (h.2.1 i).mono hx,
        fun i ↦ (h.2.2 i).mono hx⟩)
      (fun _ _ _ _ hx h ↦ h.mono hx) (fun x σ₂ h ↦ ?_) (List.range (2 * k - 1)) σ₁
      fun _ _ ↦ ⟨fun i ↦ (ha i).mono hx₁, fun i ↦ (hb i).mono hx₁, hab⟩)).imp
      fun σ' rows hx h ↦ ⟨fun i ↦ (ha i).mono (hx₁.trans hx), fun i ↦ (hb i).mono (hx₁.trans hx),
        fun i ↦ (hab i).mono hx, h⟩) fun σ₃ rows hx₃ h₃ ↦ ?_
  · obtain ⟨ha₂, hb₂, hab₂⟩ := h
    refine (spec_evalPoly a (x : ZMod p) σ₂ ha₂).bind fun σ₃ e₁ hx₃ h₁ ↦ ?_
    refine (spec_evalPoly b (x : ZMod p) σ₃ fun i ↦ (hb₂ i).mono hx₃).bind fun σ₄ e₂ hx₄ h₂ ↦ ?_
    refine (spec_mkMul (by heap_mono) h₂).bind fun σ₅ m hx₅ hm ↦ ?_
    refine (spec_evalPoly ab (x : ZMod p) σ₅ fun i ↦
      (hab₂ i).mono (hx₃.trans (hx₄.trans hx₅))).bind fun σ₆ e₃ hx₆ h₃ ↦ ?_
    exact spec_mkSub (by heap_mono) h₃
  · refine .pure ⟨rfl, h₃.2.2.1, rows, rfl, ?_⟩
    exact List.forall₂_map_right_iff.mpr h₃.2.2.2

/-- inner's row at point `x`, which is `t(x) - (ab(x) - (p'(x)·q(x) + r(x)))`. -/
def innerVal {k : ℕ} (vab vt : Fin (2 * k - 1) → Option (ZMod p))
    (vp vq vr : Fin k → Option (ZMod p)) (x : ℕ) : Option (ZMod p) :=
  osub (polyVal vt x)
    (osub (polyVal vab x) (oadd (omul (polyVal vp x) (polyVal vq x)) (polyVal vr x)))

/-- `inner` pushes the row of each point, the last point first. -/
theorem spec_inner {k : ℕ} (cs : Array ExprRef) (ab t : Vector ExprRef (2 * k - 1))
    (p' q r : Vector ExprRef k) {vab vt : Fin (2 * k - 1) → Option (ZMod p)}
    {vp vq vr : Fin k → Option (ZMod p)} (σ : HashConsSt p)
    (hab : ∀ i, HasVal Γ σ ab[i] (vab i)) (ht : ∀ i, HasVal Γ σ t[i] (vt i))
    (hp : ∀ i, HasVal Γ σ p'[i] (vp i)) (hq : ∀ i, HasVal Γ σ q[i] (vq i))
    (hr : ∀ i, HasVal Γ σ r[i] (vr i)) :
    MonotonicSpec (ConstraintSystem.inner cs ab t p' q r) σ fun σ' res ↦
      ∃ new : Array ExprRef, res = cs ++ new ∧
      List.Forall₂ (HasVal Γ σ') new.toList
        ((List.range (2 * k - 1)).map (innerVal vab vt vp vq vr)).reverse := by
  unfold ConstraintSystem.inner
  refine MonotonicSpec.foldrM
    (P := fun σ' (_ : ℕ) ↦ (∀ i, HasVal Γ σ' ab[i] (vab i)) ∧ (∀ i, HasVal Γ σ' t[i] (vt i)) ∧
      (∀ i, HasVal Γ σ' p'[i] (vp i)) ∧ (∀ i, HasVal Γ σ' q[i] (vq i)) ∧
      ∀ i, HasVal Γ σ' r[i] (vr i))
    (fun σ' (xs : List ℕ) res ↦ ∃ new : Array ExprRef, res = cs ++ new ∧
      List.Forall₂ (HasVal Γ σ') new.toList (xs.map (innerVal vab vt vp vq vr)).reverse)
    (fun _ _ _ hx h ↦ ⟨fun i ↦ (h.1 i).mono hx, fun i ↦ (h.2.1 i).mono hx,
      fun i ↦ (h.2.2.1 i).mono hx, fun i ↦ (h.2.2.2.1 i).mono hx, fun i ↦ (h.2.2.2.2 i).mono hx⟩)
    (fun x xs res σ₂ hP hres ↦ ?_) _ cs σ (fun _ _ ↦ ⟨hab, ht, hp, hq, hr⟩) ⟨#[], by simp, .nil⟩
  obtain ⟨hab₂, ht₂, hp₂, hq₂, hr₂⟩ := hP
  obtain ⟨new, hcs, hnew⟩ := hres
  refine (spec_evalPoly p' (x : ZMod p) σ₂ hp₂).bind fun σ₃ e₁ hx₃ h₁ ↦ ?_
  refine (spec_evalPoly q (x : ZMod p) σ₃ fun i ↦ (hq₂ i).mono hx₃).bind fun σ₄ e₂ hx₄ h₂ ↦ ?_
  refine (spec_mkMul (by heap_mono) h₂).bind fun σ₅ m hx₅ hm ↦ ?_
  refine (spec_evalPoly r (x : ZMod p) σ₅ fun i ↦ (hr₂ i).mono (by heap_chain)).bind
    fun σ₆ e₃ hx₆ h₃ ↦ ?_
  refine (spec_mkAdd (by heap_mono) h₃).bind fun σ₇ s hx₇ hs ↦ ?_
  refine (spec_evalPoly ab (x : ZMod p) σ₇ fun i ↦ (hab₂ i).mono (by heap_chain)).bind
    fun σ₈ e₄ hx₈ h₄ ↦ ?_
  refine (spec_mkSub h₄ (by heap_mono)).bind fun σ₉ d hx₉ hd ↦ ?_
  refine (spec_evalPoly t (x : ZMod p) σ₉ fun i ↦ (ht₂ i).mono (by heap_chain)).bind
    fun σ₁₀ e₅ hx₁₀ h₅ ↦ ?_
  refine (spec_mkSub h₅ (by heap_mono)).bind fun σ₁₁ row hx₁₁ hrow ↦ .pure ?_
  refine ⟨new.push row, by rw [hcs, Array.append_push], ?_⟩
  simp only [List.map_cons, List.reverse_cons, Array.toList_push]
  exact List.rel_append (hnew.imp fun _ _ h ↦ h.mono (by heap_chain)) (.cons hrow .nil)

/-- The carry row of limb `i` and the range check of its offset carry, with bits from `m`. -/
def carryStepVals (Γ : VarStore p) (nc w n : ℕ) (tv : ℕ → Option (ZMod p)) (i m : ℕ) :
    List (Option (ZMod p)) :=
  osub (if i = 0 then tv i else oadd (tv i) Γ[nc + (i - 1)]?) (omul (some (2 ^ w)) Γ[nc + i]?) ::
    num2bitsVals Γ m (w + Nat.clog 2 n + 2) (oadd Γ[nc + i]? (some ((n : ZMod p) * 2 ^ (w + 1))))

/-- The carry rows of the limbs in `is`, the last one first, with bits from `m`. -/
def carryRowsVals (Γ : VarStore p) (nc w n : ℕ) (tv : ℕ → Option (ZMod p)) (m : ℕ) :
    List (Fin (n - 1)) → List (Option (ZMod p))
  | [] => []
  | i :: is => carryRowsVals Γ nc w n tv m is ++
      carryStepVals Γ nc w n tv i (m + is.length * (w + Nat.clog 2 n + 2))

/-- check_carry_zero's rows on `n` limbs of values `tv`, with the carries from `nc`. -/
def carryVals (Γ : VarStore p) (nc w n : ℕ) (tv : ℕ → Option (ZMod p)) : List (Option (ZMod p)) :=
  if n = 0 then [] else
    carryRowsVals Γ nc w n tv (nc + (n - 1)) (List.finRange (n - 1)) ++
      [oadd (tv (n - 1)) (if n = 1 then some 0 else Γ[nc + (n - 2)]?)]

/-- `check_carry_zero` makes the carries, their rows and their range checks, then the overflow
row. -/
theorem spec_check_carry_zero {n : ℕ} (cs : Array ExprRef) (nc w : ℕ) (t : Vector ExprRef n)
    {tv : ℕ → Option (ZMod p)} (σ : HashConsSt p) (ht : ∀ i : Fin n, HasVal Γ σ t[i] (tv i)) :
    MonotonicSpec (check_carry_zero cs nc w t) σ fun σ' res ↦
      res.2 = nc + (if n = 0 then 0 else (n - 1) * (1 + (w + Nat.clog 2 n + 2))) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (carryVals Γ nc w n tv) := by
  unfold check_carry_zero
  split
  · rename_i hn
    exact .pure ⟨by simp, #[], by simp, by simp [carryVals, hn]⟩
  rename_i hn
  refine (spec_allocUnchecked Γ nc (n - 1) σ).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨carry, n₁⟩
  obtain ⟨hn₁, hcar⟩ := h₁
  simp only at hn₁ hcar
  subst hn₁
  dsimp only
  refine MonotonicSpec.bind (Q := fun σ' (res : Array ExprRef × ℕ) ↦
      ((∀ i : Fin n, HasVal Γ σ' t[i] (tv i)) ∧
        ∀ i : Fin (n - 1), HasVal Γ σ' carry[i] Γ[nc + i]?) ∧
      res.2 = nc + (n - 1) + (n - 1) * (w + Nat.clog 2 n + 2) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ List.Forall₂ (HasVal Γ σ') new.toList
        (carryRowsVals Γ nc w n tv (nc + (n - 1)) (List.finRange (n - 1))))
    ((MonotonicSpec.foldrM
      (P := fun σ' (_ : Fin (n - 1)) ↦ (∀ i : Fin n, HasVal Γ σ' t[i] (tv i)) ∧
        ∀ i : Fin (n - 1), HasVal Γ σ' carry[i] Γ[nc + i]?)
      (fun σ' (is : List (Fin (n - 1))) (res : Array ExprRef × ℕ) ↦
        res.2 = nc + (n - 1) + is.length * (w + Nat.clog 2 n + 2) ∧
        ∃ new : Array ExprRef, res.1 = cs ++ new ∧ List.Forall₂ (HasVal Γ σ') new.toList
          (carryRowsVals Γ nc w n tv (nc + (n - 1)) is))
      (fun _ _ _ hx h ↦ ⟨fun i ↦ (h.1 i).mono hx, fun i ↦ (h.2 i).mono hx⟩)
      (fun i is res σ₂ hP hres ↦ ?_) (List.finRange (n - 1)) (cs, nc + (n - 1)) σ₁
      (fun _ _ ↦ ⟨fun i ↦ (ht i).mono hx₁, hcar⟩) ⟨by simp, #[], by simp, .nil⟩).imp
      fun σ' res hx h ↦ ⟨⟨fun i ↦ (ht i).mono (hx₁.trans hx), fun i ↦ (hcar i).mono hx⟩,
        by simpa using h.1, h.2⟩) fun σ₃ r₃ hx₃ h₃ ↦ ?_
  · -- the row and the range check of carry `i`
    rcases res with ⟨cs₂, n₂⟩
    obtain ⟨ht₂, hcar₂⟩ := hP
    obtain ⟨hn₂, new, hcs₂, hnew⟩ := hres
    simp only at hn₂ hcs₂
    dsimp only
    refine MonotonicSpec.dite_bind (Q := fun σ' e ↦
        HasVal Γ σ' e (if i.val = 0 then tv i else oadd (tv i) Γ[nc + (i.val - 1)]?))
      (fun h ↦ .pure (by rw [if_pos h]; exact ht₂ ⟨i, by omega⟩))
      (fun h ↦ (spec_mkAdd (ht₂ ⟨i, by omega⟩) (hcar₂ _)).imp fun _ _ _ h' ↦ by
        rw [if_neg h]; exact h')
      fun σ₄ e hx₄ he ↦ ?_
    refine (spec_mkConstant Γ (2 ^ w) σ₄).bind fun σ₅ c hx₅ hc ↦ ?_
    refine (spec_mkMul hc ((hcar₂ i).mono (by heap_chain))).bind fun σ₆ m hx₆ hm ↦ ?_
    refine (spec_mkSub (by heap_mono) hm).bind fun σ₇ row hx₇ hrow ↦ ?_
    refine (spec_mkConstant Γ ((n : ZMod p) * 2 ^ (w + 1)) σ₇).bind fun σ₈ c' hx₈ hc' ↦ ?_
    refine (spec_mkAdd ((hcar₂ i).mono (by heap_chain)) hc').bind fun σ₉ ex hx₉ hex ↦ ?_
    refine (spec_num2bits (cs₂.push row) n₂ (w + Nat.clog 2 n + 2) σ₉ hex).bind
      fun σ₁₀ r hx₁₀ hr ↦ ?_
    rcases r with ⟨_, cs₃, n₃⟩
    obtain ⟨hn₃, new₃, hcs₃, hnew₃⟩ := hr
    simp only at hn₃ hcs₃
    refine .pure ⟨by rw [hn₃, hn₂, List.length_cons]; ring, new.push row ++ new₃,
      by rw [hcs₃, hcs₂]; simp only [Array.push_eq_append, Array.append_assoc], ?_⟩
    simp only [carryRowsVals, carryStepVals, Array.toList_append, Array.toList_push]
    rw [← hn₂, List.append_assoc, List.singleton_append]
    exact List.rel_append (hnew.imp fun _ _ h ↦ h.mono (by heap_chain))
      (.cons (hrow.mono (by heap_chain)) hnew₃)
  · -- the overflow row
    rcases r₃ with ⟨cs₃, n₃⟩
    obtain ⟨⟨ht₃, hcar₃⟩, hn₃, new, hcs₃, hnew⟩ := h₃
    simp only at hn₃ hcs₃
    dsimp only
    refine MonotonicSpec.dite_bind (Q := fun σ' x ↦
        HasVal Γ σ' x (if n = 1 then some 0 else Γ[nc + (n - 2)]?))
      (fun h ↦ (spec_mkConstant Γ 0 σ₃).imp fun _ _ _ h' ↦ by rw [if_pos h]; exact h')
      (fun h ↦ .pure (by rw [if_neg h]; exact hcar₃ ⟨n - 2, by omega⟩))
      fun σ₄ x hx₄ hxv ↦ ?_
    refine (spec_mkAdd ((ht₃ ⟨n - 1, by omega⟩).mono hx₄) hxv).bind fun σ₅ o hx₅ ho ↦ .pure ?_
    refine ⟨by rw [hn₃]; dsimp only; ring, new.push o,
      by rw [hcs₃]; simp only [Array.push_eq_append, Array.append_assoc], ?_⟩
    simp only [carryVals, if_neg hn, Array.toList_push]
    exact List.rel_append (hnew.imp fun _ _ h ↦ h.mono (hx₄.trans hx₅)) (.cons ho .nil)

/-- `mkNot` gives `1 - a`. -/
theorem spec_mkNot {a : ExprRef} {va : Option (ZMod p)} (σ : HashConsSt p)
    (ha : HasVal Γ σ a va) :
    MonotonicSpec (mkNot a) σ fun σ' r ↦ HasVal Γ σ' r (osub (some 1) va) := by
  unfold mkNot
  exact (spec_mkConstant Γ 1 σ).bind fun σ₁ c hx₁ hc ↦ spec_mkSub hc (by heap_mono)

/-- `x ∨ y` on bits, which is `x + y - x·y`. -/
def orVal (x y : Option (ZMod p)) : Option (ZMod p) := osub (oadd x y) (omul x y)

/-- `mkOr` gives `a + b - a·b`. -/
theorem spec_mkOr {a b : ExprRef} {va vb : Option (ZMod p)} (σ : HashConsSt p)
    (ha : HasVal Γ σ a va) (hb : HasVal Γ σ b vb) :
    MonotonicSpec (mkOr a b) σ fun σ' r ↦ HasVal Γ σ' r (orVal va vb) := by
  unfold mkOr
  refine (spec_mkAdd ha hb).bind fun σ₁ s hx₁ hs ↦ ?_
  refine (spec_mkMul (by heap_mono) (by heap_mono)).bind fun σ₂ m hx₂ hm ↦ ?_
  exact spec_mkSub (by heap_mono) hm

/-- `(1 - L)·(A - B + 2^w - 1)`, the value num2bits checks at a limb under the flag `L`. -/
def limbInput (w : ℕ) (L A B : Option (ZMod p)) : Option (ZMod p) :=
  omul (osub (some 1) L) (oadd (osub A B) (some ((2 ^ w : ZMod p) - 1)))

/-- The running flag after the limb whose isZero flag is the variable `n + w + 1`. -/
def nextFlag (Γ : VarStore p) (n w : ℕ) (L : Option (ZMod p)) : Option (ZMod p) :=
  orVal L (osub (some 1) Γ[n + w + 1]?)

/-- check_lt_impl's rows from the flag `L`, with allocations from `n` and flags from `s`, the top
limb first. -/
def ltVals (Γ : VarStore p) (w : ℕ) : {k : ℕ} → ℕ → ℕ → Option (ZMod p) →
    (Fin k → Option (ZMod p)) → (Fin k → Option (ZMod p)) → List (Option (ZMod p))
  | 0, _, _, L, _, _ => [osub L (some 1)]
  | k + 1, n, s, L, va, vb =>
    num2bitsVals Γ n w (limbInput w L (va (Fin.last k)) (vb (Fin.last k))) ++
      isZeroVals Γ (n + w) (osub (va (Fin.last k)) (vb (Fin.last k))) ++
      [osub Γ[s]? (nextFlag Γ n w L)] ++
      ltVals Γ w (n + w + 2) (s + 1) Γ[s]? (fun i ↦ va i.castSucc) (fun i ↦ vb i.castSucc)

/-- `check_lt_impl` range-checks each limb difference under the running flag, from the top limb. -/
theorem spec_check_lt_impl (w : ℕ) :
    ∀ {k : ℕ} (cs : Array ExprRef) (n s : ℕ) (isLt : ExprRef) (a b : Vector ExprRef k)
      {vL : Option (ZMod p)} {va vb : Fin k → Option (ZMod p)} (σ : HashConsSt p),
      HasVal Γ σ isLt vL → (∀ i, HasVal Γ σ a[i] (va i)) → (∀ i, HasVal Γ σ b[i] (vb i)) →
      MonotonicSpec (check_lt_impl cs n w s isLt a b) σ fun σ' res ↦ res.2 = n + k * (w + 2) ∧
        ∃ new : Array ExprRef, res.1 = cs ++ new ∧
          List.Forall₂ (HasVal Γ σ') new.toList (ltVals Γ w n s vL va vb)
  | 0, cs, n, s, isLt, a, b, vL, va, vb, σ, hL, _, _ => by
    unfold check_lt_impl
    refine (spec_mkConstant Γ 1 σ).bind fun σ₁ c hx₁ hc ↦ ?_
    refine (spec_mkSub (by heap_mono) hc).bind fun σ₂ d hx₂ hd ↦ ?_
    exact .pure ⟨by simp, #[d], by simp only [Array.push_eq_append], .cons hd .nil⟩
  | k + 1, cs, n, s, isLt, a, b, vL, va, vb, σ, hL, ha, hb => by
    unfold check_lt_impl
    dsimp only
    refine (spec_mkConstant Γ 1 σ).bind fun σ₁ c1 hx₁ hc1 ↦ ?_
    refine (spec_mkSub hc1 (by heap_mono)).bind fun σ₂ s1 hx₂ hs1 ↦ ?_
    refine (spec_mkSub ((ha (Fin.last k)).mono (by heap_chain))
      ((hb (Fin.last k)).mono (by heap_chain))).bind fun σ₃ d hx₃ hd ↦ ?_
    refine (spec_mkConstant Γ ((2 ^ w : ZMod p) - 1) σ₃).bind fun σ₄ c2 hx₄ hc2 ↦ ?_
    refine (spec_mkAdd (by heap_mono) hc2).bind fun σ₅ ad hx₅ had ↦ ?_
    refine (spec_mkMul (by heap_mono) had).bind fun σ₆ e hx₆ he ↦ ?_
    refine (spec_num2bits cs n w σ₆ he).bind fun σ₇ r1 hx₇ h1 ↦ ?_
    rcases r1 with ⟨_, cs1, n1⟩
    obtain ⟨hn1, new1, hcs1, hv1⟩ := h1
    simp only at hn1 hcs1
    subst hn1 hcs1
    refine (spec_mkSub ((ha (Fin.last k)).mono (by heap_chain))
      ((hb (Fin.last k)).mono (by heap_chain))).bind fun σ₈ d2 hx₈ hd2 ↦ ?_
    refine (spec_isZero (cs ++ new1) (n + w) σ₈ hd2).bind fun σ₉ r2 hx₉ h2 ↦ ?_
    rcases r2 with ⟨isz, cs2, n2⟩
    obtain ⟨hn2, ho, new2, hcs2, hv2⟩ := h2
    simp only at hn2 ho hcs2
    subst hn2 hcs2
    refine (spec_mkNot σ₉ ho).bind fun σ₁₀ nt hx₁₀ hnt ↦ ?_
    refine (spec_mkOr σ₁₀ (hL.mono (by heap_chain)) hnt).bind fun σ₁₁ l' hx₁₁ hl' ↦ ?_
    refine (spec_mkVar Γ s σ₁₁).bind fun σ₁₂ v hx₁₂ hv ↦ ?_
    refine (spec_mkSub hv (by heap_mono)).bind fun σ₁₃ sh hx₁₃ hsh ↦ ?_
    refine (spec_check_lt_impl w _ _ _ _ _ _ σ₁₃ (hv.mono hx₁₃)
      (va := fun i ↦ va i.castSucc) (vb := fun i ↦ vb i.castSucc)
      (fun i ↦ by simpa using (ha i.castSucc).mono (by heap_chain))
      (fun i ↦ by simpa using (hb i.castSucc).mono (by heap_chain))).imp
      fun σ' res hx' ⟨hn3, new3, hcs3, hv3⟩ ↦
        ⟨by rw [hn3]; ring, new1 ++ new2 ++ #[sh] ++ new3, ?_, ?_⟩
    · rw [hcs3]
      simp only [Array.append_assoc, Array.push_eq_append]
    · simp only [ltVals, Array.toList_append, List.append_assoc]
      exact List.rel_append (hv1.imp fun _ _ h ↦ h.mono (by heap_chain))
        (List.rel_append (hv2.imp fun _ _ h ↦ h.mono (by heap_chain))
          (List.rel_append (.cons (hsh.mono hx') .nil) hv3))

/-- `check_lt` starts the flag at `0` and puts the shared flags after its allocations. -/
theorem spec_check_lt {k : ℕ} (cs : Array ExprRef) (n w : ℕ) (a b : Vector ExprRef k)
    {va vb : Fin k → Option (ZMod p)} (σ : HashConsSt p) (ha : ∀ i, HasVal Γ σ a[i] (va i))
    (hb : ∀ i, HasVal Γ σ b[i] (vb i)) :
    MonotonicSpec (check_lt cs n w a b) σ fun σ' res ↦ res.2 = n + k * (w + 3) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧
        List.Forall₂ (HasVal Γ σ') new.toList (ltVals Γ w n (n + k * (w + 2)) (some 0) va vb) := by
  unfold check_lt
  refine (spec_mkConstant Γ 0 σ).bind fun σ₁ z hx₁ hz ↦ ?_
  refine (spec_check_lt_impl w cs n _ z a b σ₁ hz (fun i ↦ (ha i).mono hx₁)
    fun i ↦ (hb i).mono hx₁).bind fun σ₂ res _ h ↦ ?_
  rcases res with ⟨cs', n'⟩
  obtain ⟨hn', new, hcs', hv⟩ := h
  refine .pure ⟨by simp only at hn' ⊢; rw [hn']; ring, new, hcs', ?_⟩
  simpa [num2bits.numAllocStep, isZero.numAllocStep] using hv

/-- fpmul's rows on its block from `n`, for limbs of values `va`, `vb` and `vp`. -/
def fpMulVals (Γ : VarStore p) (n w k : ℕ) (va vb vp : Fin k → Option (ZMod p)) :
    List (Option (ZMod p)) :=
  let nab := n + 3 * (k * w)
  let nq := nab + (2 * k - 1)
  let nr := nq + k + k * w
  let nt := nr + k + k * w
  let nc := nt + (2 * k - 1)
  let nl := nc + (if 2 * k - 1 = 0 then 0
    else (2 * k - 1 - 1) * (1 + (w + Nat.clog 2 (2 * k - 1) + 2)))
  rcVals Γ n w (List.ofFn va) ++ rcVals Γ (n + k * w) w (List.ofFn vb) ++
    rcVals Γ (n + 2 * (k * w)) w (List.ofFn vp) ++ polyVals Γ nab va vb ++
    rcVals Γ (nq + k) w (List.ofFn fun i : Fin k ↦ Γ[nq + i]?) ++
    rcVals Γ (nr + k) w (List.ofFn fun i : Fin k ↦ Γ[nr + i]?) ++
    ((List.range (2 * k - 1)).map (innerVal (fun i ↦ Γ[nab + i]?) (fun i ↦ Γ[nt + i]?) vp
      (fun i ↦ Γ[nq + i]?) (fun i ↦ Γ[nr + i]?))).reverse ++
    carryVals Γ nc w (2 * k - 1) (fun j ↦ Γ[nt + j]?) ++
    ltVals Γ w nl (nl + k * (w + 2)) (some 0) (fun i ↦ Γ[nr + i]?) vp

/-- The values of fpmul_impl's rows and outputs from the values of its limbs. -/
theorem spec_fpMul_impl (n w k : ℕ) (a b p' : Vector ExprRef k)
    {va vb vp : Fin k → Option (ZMod p)} (σ : HashConsSt p) (ha : ∀ i, HasVal Γ σ a[i] (va i))
    (hb : ∀ i, HasVal Γ σ b[i] (vb i)) (hp : ∀ i, HasVal Γ σ p'[i] (vp i)) :
    MonotonicSpec (fpMul_impl n w k a b p') σ fun σ' res ↦
      (∀ i : Fin k, HasVal Γ σ' res.1[i] Γ[n + (3 * (k * w) + (2 * k - 1) + (k + k * w)) + i]?) ∧
      List.Forall₂ (HasVal Γ σ') res.2.1.toList (fpMulVals Γ n w k va vb vp) := by
  unfold fpMul_impl
  refine (spec_rangeCheckInputs #[] n w a b p' σ ha hb hp).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨cs₁, n₁⟩
  obtain ⟨hn₁, new₁, hcs₁, hv₁⟩ := h₁
  simp only [Array.empty_append] at hn₁ hcs₁
  subst n₁ cs₁
  dsimp only
  refine (spec_polyMult new₁ _ a b σ₁ (fun i ↦ (ha i).mono hx₁)
    (fun i ↦ (hb i).mono hx₁)).bind fun σ₂ r₂ hx₂ h₂ ↦ ?_
  rcases r₂ with ⟨ab, cs₂, n₂⟩
  obtain ⟨hn₂, hab, new₂, hcs₂, hv₂⟩ := h₂
  simp only at hn₂ hab hcs₂
  subst hn₂ hcs₂
  dsimp only
  refine (spec_allocRangeChecked Γ _ _ k w σ₂).bind fun σ₃ r₃ hx₃ h₃ ↦ ?_
  rcases r₃ with ⟨q, cs₃, n₃⟩
  obtain ⟨hn₃, hq, new₃, hcs₃, hv₃⟩ := h₃
  simp only at hn₃ hq hcs₃
  subst hn₃ hcs₃
  dsimp only
  refine (spec_allocRangeChecked Γ _ _ k w σ₃).bind fun σ₄ r₄ hx₄ h₄ ↦ ?_
  rcases r₄ with ⟨r, cs₄, n₄⟩
  obtain ⟨hn₄, hr, new₄, hcs₄, hv₄⟩ := h₄
  simp only at hn₄ hr hcs₄
  subst hn₄ hcs₄
  dsimp only
  refine (spec_allocUnchecked Γ _ (2 * k - 1) σ₄).bind fun σ₅ r₅ hx₅ h₅ ↦ ?_
  rcases r₅ with ⟨t, n₅⟩
  obtain ⟨hn₅, ht⟩ := h₅
  simp only at hn₅ ht
  subst hn₅
  dsimp only
  refine (spec_inner _ ab t p' q r σ₅ (fun i ↦ (hab i).mono (by heap_chain)) ht
    (fun i ↦ (hp i).mono (by heap_chain)) (fun i ↦ (hq i).mono (by heap_chain))
    (fun i ↦ (hr i).mono hx₅)).bind fun σ₆ cs₆ hx₆ h₆ ↦ ?_
  obtain ⟨new₆, hcs₆, hv₆⟩ := h₆
  subst hcs₆
  refine (spec_check_carry_zero _ _ w t σ₆ (tv := fun j ↦ Γ[_ + j]?)
    fun i ↦ (ht i).mono hx₆).bind fun σ₇ r₇ hx₇ h₇ ↦ ?_
  rcases r₇ with ⟨cs₇, n₇⟩
  obtain ⟨hn₇, new₇, hcs₇, hv₇⟩ := h₇
  simp only at hn₇ hcs₇
  subst hn₇ hcs₇
  dsimp only
  refine (spec_check_lt _ _ w r p' σ₇ (fun i ↦ (hr i).mono (by heap_chain))
    (fun i ↦ (hp i).mono (by heap_chain))).bind fun σ₈ r₈ hx₈ h₈ ↦ ?_
  rcases r₈ with ⟨cs₈, n₈⟩
  obtain ⟨hn₈, new₈, hcs₈, hv₈⟩ := h₈
  simp only at hn₈ hcs₈
  subst hcs₈
  refine .pure ⟨fun i ↦ by simpa [Nat.add_assoc] using (hr i).mono (by heap_chain), ?_⟩
  simp only [fpMulVals, Array.toList_append]
  exact List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append
    (List.rel_append (hv₁.imp fun _ _ h ↦ h.mono (by heap_chain))
      (hv₂.imp fun _ _ h ↦ h.mono (by heap_chain)))
      (hv₃.imp fun _ _ h ↦ h.mono (by heap_chain)))
      (hv₄.imp fun _ _ h ↦ h.mono (by heap_chain)))
      (hv₆.imp fun _ _ h ↦ h.mono (by heap_chain)))
      (hv₇.imp fun _ _ h ↦ h.mono hx₈)) hv₈

/-- The values of fpmul's rows and outputs from the values of its limbs, all `1` when the field
bound fails. -/
theorem spec_fpMul (cs : Array ExprRef) (n w k : ℕ) (a b p' : Vector ExprRef k)
    {va vb vp : Fin k → Option (ZMod p)} (σ : HashConsSt p) (ha : ∀ i, HasVal Γ σ a[i] (va i))
    (hb : ∀ i, HasVal Γ σ b[i] (vb i)) (hp : ∀ i, HasVal Γ σ p'[i] (vp i)) :
    MonotonicSpec (fpMul cs n w k a b p') σ fun σ' res ↦
      (∀ i : Fin k, HasVal Γ σ' res.1[i] Γ[n + (3 * (k * w) + (2 * k - 1) + (k + k * w)) + i]?) ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ List.Forall₂ (HasVal Γ σ') new.toList
        (if 2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p then fpMulVals Γ n w k va vb vp
          else (fpMulVals Γ n w k va vb vp).map fun _ ↦ some 1) := by
  unfold fpMul
  refine (spec_fpMul_impl n w k a b p' σ ha hb hp).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨r, rows, n₁⟩
  obtain ⟨hr, hv⟩ := h₁
  dsimp only at hr hv ⊢
  split
  · rename_i hw
    exact .pure ⟨hr, rows, rfl, hv⟩
  · rename_i hw
    refine (spec_mkConstant Γ 1 σ₁).bind fun σ₂ one hx₂ hone ↦ .pure ?_
    refine ⟨fun i ↦ (hr i).mono hx₂, rows.map fun _ ↦ one, rfl, ?_⟩
    rw [Array.toList_map]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hv.imp fun _ _ _ ↦ hone))

end Values

/-! ### Growth of the heap -/

/-- isZero extends the heap and moves the counter by two, with no hypothesis. -/
theorem spec_isZero_numAlloc (cs : Array ExprRef) (n : ℕ) (e : ExprRef) (σ : HashConsSt p) :
    MonotonicSpec (isZero cs n e) σ fun _ res ↦ res.2.2 = n + 2 := by
  unfold isZero
  exact (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦ .pure rfl

/-- `allocUnchecked` extends the heap. -/
theorem wellFormed_allocUnchecked {n m : ℕ} {σ : HashConsSt p} :
    (allocUnchecked (p := p) n m).wellFormed σ := by
  suffices h : MonotonicSpec (allocUnchecked (p := p) n m) σ fun _ _ ↦ True from h.1
  unfold allocUnchecked
  exact (MonotonicSpec.ofFnM (R := fun _ _ _ ↦ True) (fun _ _ _ _ _ _ ↦ trivial) _
    (fun _ _ ↦ MonotonicSpec.of_wellFormed wellFormed_mkVar) σ).bind fun _ _ _ _ ↦ .pure trivial

/-- `rangeCheckVec` extends the heap. -/
theorem wellFormed_rangeCheckVec {k : ℕ} {cs : Array ExprRef} {n w : ℕ} {vec : Vector ExprRef k}
    {σ : HashConsSt p} : (rangeCheckVec cs n w vec).wellFormed σ := by
  suffices h : MonotonicSpec (rangeCheckVec cs n w vec) σ fun _ _ ↦ True from h.1
  unfold rangeCheckVec
  rw [← Vector.foldrM_toList]
  refine MonotonicSpec.foldrM (P := fun _ _ ↦ True) (fun _ _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
    (fun e _ res σ₁ _ _ ↦ ?_) _ _ σ (fun _ _ ↦ trivial) trivial
  rcases res with ⟨cs₁, n₁⟩
  exact (spec_num2bits_numAlloc cs₁ n₁ w e σ₁).bind fun _ r _ _ ↦ by
    rcases r with ⟨_, _, _⟩
    exact .pure trivial

/-- `rangeCheckInputs` extends the heap. -/
theorem wellFormed_rangeCheckInputs {k : ℕ} {cs : Array ExprRef} {n w : ℕ}
    {a b p' : Vector ExprRef k} {σ : HashConsSt p} :
    (rangeCheckInputs cs n w a b p').wellFormed σ := by
  suffices h : MonotonicSpec (rangeCheckInputs cs n w a b p') σ fun _ _ ↦ True from h.1
  unfold rangeCheckInputs
  refine (MonotonicSpec.of_wellFormed wellFormed_rangeCheckVec).bind fun _ r₁ _ _ ↦ ?_
  rcases r₁ with ⟨_, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_rangeCheckVec).bind fun _ r₂ _ _ ↦ ?_
  rcases r₂ with ⟨_, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_rangeCheckVec).bind fun _ r₃ _ _ ↦ ?_
  rcases r₃ with ⟨_, _⟩
  exact .pure trivial

/-- `allocRangeChecked` extends the heap. -/
theorem wellFormed_allocRangeChecked {cs : Array ExprRef} {n k w : ℕ} {σ : HashConsSt p} :
    (allocRangeChecked cs n k w).wellFormed σ := by
  suffices h : MonotonicSpec (allocRangeChecked cs n k w) σ fun _ _ ↦ True from h.1
  unfold allocRangeChecked
  refine (MonotonicSpec.of_wellFormed wellFormed_allocUnchecked).bind fun _ r₁ _ _ ↦ ?_
  rcases r₁ with ⟨_, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_rangeCheckVec).bind fun _ r₂ _ _ ↦ ?_
  rcases r₂ with ⟨_, _⟩
  exact .pure trivial

/-- `evalPoly` extends the heap. -/
theorem wellFormed_evalPoly {k : ℕ} {coeffs : Vector ExprRef k} {x : ZMod p} {σ : HashConsSt p} :
    (evalPoly coeffs x).wellFormed σ := by
  suffices h : MonotonicSpec (evalPoly coeffs x) σ fun _ _ ↦ True from h.1
  unfold evalPoly
  exact (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun σ₁ _ _ _ ↦
    MonotonicSpec.foldrM (P := fun _ _ ↦ True) (fun _ _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
      (fun _ _ _ _ _ _ ↦ (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
        (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
          MonotonicSpec.of_wellFormed wellFormed_mkAdd) _ _ σ₁ (fun _ _ ↦ trivial) trivial

/-- `polyMult` extends the heap. -/
theorem wellFormed_polyMult {k : ℕ} {cs : Array ExprRef} {n : ℕ} {a b : Vector ExprRef k}
    {σ : HashConsSt p} : (polyMult cs n a b).wellFormed σ := by
  suffices h : MonotonicSpec (polyMult cs n a b) σ fun _ _ ↦ True from h.1
  unfold polyMult assertPolyEqProd
  refine (MonotonicSpec.of_wellFormed wellFormed_allocUnchecked).bind fun σ₁ r₁ _ _ ↦ ?_
  rcases r₁ with ⟨_, _⟩
  dsimp only
  rw [Array.mapM_eq_mapM_toList]
  refine MonotonicSpec.bind (Q := fun _ _ ↦ True)
    (MonotonicSpec.map ((MonotonicSpec.mapM (P := fun _ _ ↦ True) (R := fun _ _ _ ↦ True)
      (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ ↦ ?_) _ σ₁
      fun _ _ ↦ trivial).imp fun _ _ _ _ ↦ trivial)) fun _ _ _ _ ↦ .pure trivial
  exact (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    MonotonicSpec.of_wellFormed wellFormed_mkSub

/-- `inner` extends the heap. -/
theorem wellFormed_inner {k : ℕ} {cs : Array ExprRef} {ab t : Vector ExprRef (2 * k - 1)}
    {p' q r : Vector ExprRef k} {σ : HashConsSt p} :
    (ConstraintSystem.inner cs ab t p' q r).wellFormed σ := by
  suffices h : MonotonicSpec (ConstraintSystem.inner cs ab t p' q r) σ fun _ _ ↦ True from h.1
  unfold ConstraintSystem.inner
  refine MonotonicSpec.foldrM (P := fun _ _ ↦ True) (fun _ _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ ↦ ?_) _ _ σ (fun _ _ ↦ trivial) trivial
  exact (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkAdd).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_evalPoly).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ .pure trivial

/-- `check_carry_zero` extends the heap. -/
theorem wellFormed_check_carry_zero {n : ℕ} {cs : Array ExprRef} {nc w : ℕ}
    {t : Vector ExprRef n} {σ : HashConsSt p} : (check_carry_zero cs nc w t).wellFormed σ := by
  suffices h : MonotonicSpec (check_carry_zero cs nc w t) σ fun _ _ ↦ True from h.1
  unfold check_carry_zero
  split
  · exact .pure trivial
  refine (MonotonicSpec.of_wellFormed wellFormed_allocUnchecked).bind fun σ₁ r₁ _ _ ↦ ?_
  rcases r₁ with ⟨_, _⟩
  dsimp only
  refine MonotonicSpec.bind (Q := fun _ _ ↦ True)
    (MonotonicSpec.foldrM (P := fun _ _ ↦ True) (fun _ _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
      (fun _ _ res _ _ _ ↦ ?_) _ _ σ₁ (fun _ _ ↦ trivial) trivial) fun _ r₃ _ _ ↦ ?_
  · rcases res with ⟨_, _⟩
    dsimp only
    refine MonotonicSpec.dite_bind (Q := fun _ _ ↦ True) (fun _ ↦ .pure trivial)
      (fun _ ↦ MonotonicSpec.of_wellFormed wellFormed_mkAdd) fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkAdd).bind fun _ _ _ _ ↦ ?_
    refine (spec_num2bits_numAlloc _ _ _ _ _).bind fun _ r _ _ ↦ ?_
    rcases r with ⟨_, _, _⟩
    exact .pure trivial
  · rcases r₃ with ⟨_, _⟩
    dsimp only
    refine MonotonicSpec.dite_bind (Q := fun _ _ ↦ True)
      (fun _ ↦ MonotonicSpec.of_wellFormed wellFormed_mkConstant) (fun _ ↦ .pure trivial)
      fun _ _ _ _ ↦ ?_
    exact (MonotonicSpec.of_wellFormed wellFormed_mkAdd).bind fun _ _ _ _ ↦ .pure trivial

/-- `mkNot` extends the heap. -/
theorem wellFormed_mkNot {a : ExprRef} {σ : HashConsSt p} : (mkNot a).wellFormed σ := by
  suffices h : MonotonicSpec (mkNot a) σ fun _ _ ↦ True from h.1
  unfold mkNot
  exact (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
    MonotonicSpec.of_wellFormed wellFormed_mkSub

/-- `mkOr` extends the heap. -/
theorem wellFormed_mkOr {a b : ExprRef} {σ : HashConsSt p} : (mkOr a b).wellFormed σ := by
  suffices h : MonotonicSpec (mkOr a b) σ fun _ _ ↦ True from h.1
  unfold mkOr
  exact (MonotonicSpec.of_wellFormed wellFormed_mkAdd).bind fun _ _ _ _ ↦
    (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦
    MonotonicSpec.of_wellFormed wellFormed_mkSub

/-- `check_lt_impl` extends the heap. -/
theorem wellFormed_check_lt_impl {w : ℕ} :
    ∀ {k : ℕ} {cs : Array ExprRef} {n s : ℕ} {isLt : ExprRef} {a b : Vector ExprRef k}
      {σ : HashConsSt p}, (check_lt_impl cs n w s isLt a b).wellFormed σ
  | 0, cs, n, s, isLt, a, b, σ => by
    suffices h : MonotonicSpec (check_lt_impl cs n w s isLt a b) σ fun _ _ ↦ True from h.1
    unfold check_lt_impl
    exact (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦
      (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ .pure trivial
  | k + 1, cs, n, s, isLt, a, b, σ => by
    suffices h : MonotonicSpec (check_lt_impl cs n w s isLt a b) σ fun _ _ ↦ True by
      unfold HashConsM.wellFormed HashConsM.getHashConsState
      exact h.1
    unfold check_lt_impl
    dsimp only
    refine (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkAdd).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun _ _ _ _ ↦ ?_
    refine (spec_num2bits_numAlloc _ _ _ _ _).bind fun _ r1 _ _ ↦ ?_
    rcases r1 with ⟨_, _, _⟩
    refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ ?_
    refine (spec_isZero_numAlloc _ _ _ _).bind fun _ r2 _ _ ↦ ?_
    rcases r2 with ⟨_, _, _⟩
    refine (MonotonicSpec.of_wellFormed wellFormed_mkNot).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkOr).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun _ _ _ _ ↦ ?_
    refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun _ _ _ _ ↦ ?_
    exact MonotonicSpec.of_wellFormed wellFormed_check_lt_impl

/-- `check_lt` extends the heap. -/
theorem wellFormed_check_lt {k : ℕ} {cs : Array ExprRef} {n w : ℕ} {a b : Vector ExprRef k}
    {σ : HashConsSt p} : (check_lt cs n w a b).wellFormed σ := by
  suffices h : MonotonicSpec (check_lt cs n w a b) σ fun _ _ ↦ True from h.1
  unfold check_lt
  refine (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_check_lt_impl).bind fun _ r _ _ ↦ ?_
  rcases r with ⟨_, _⟩
  exact .pure trivial

/-- `fpMul_impl` extends the heap. -/
theorem wellFormed_fpMul_impl {n w k : ℕ} {a b p' : Vector ExprRef k} {σ : HashConsSt p} :
    (fpMul_impl n w k a b p').wellFormed σ := by
  suffices h : MonotonicSpec (fpMul_impl n w k a b p') σ fun _ _ ↦ True from h.1
  unfold fpMul_impl
  refine (MonotonicSpec.of_wellFormed wellFormed_rangeCheckInputs).bind fun _ r₁ _ _ ↦ ?_
  rcases r₁ with ⟨_, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_polyMult).bind fun _ r₂ _ _ ↦ ?_
  rcases r₂ with ⟨_, _, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_allocRangeChecked).bind fun _ r₃ _ _ ↦ ?_
  rcases r₃ with ⟨_, _, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_allocRangeChecked).bind fun _ r₄ _ _ ↦ ?_
  rcases r₄ with ⟨_, _, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_allocUnchecked).bind fun _ r₅ _ _ ↦ ?_
  rcases r₅ with ⟨_, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_inner).bind fun _ _ _ _ ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_check_carry_zero).bind fun _ r₇ _ _ ↦ ?_
  rcases r₇ with ⟨_, _⟩
  refine (MonotonicSpec.of_wellFormed wellFormed_check_lt).bind fun _ r₈ _ _ ↦ ?_
  rcases r₈ with ⟨_, _⟩
  exact .pure trivial

/-- fpmul's builder extends the heap. -/
theorem wellFormed_fpMul {cs : Array ExprRef} {n w k : ℕ} {a b p' : Vector ExprRef k}
    {σ : HashConsSt p} : (ConstraintSystem.fpMul cs n w k a b p').wellFormed σ := by
  suffices h : MonotonicSpec (ConstraintSystem.fpMul cs n w k a b p') σ fun _ _ ↦ True from h.1
  unfold ConstraintSystem.fpMul
  refine (MonotonicSpec.of_wellFormed wellFormed_fpMul_impl).bind fun _ r₁ _ _ ↦ ?_
  rcases r₁ with ⟨_, _, _⟩
  dsimp only
  split
  · exact .pure trivial
  · exact (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun _ _ _ _ ↦ .pure trivial

/-! ### Variables of the rows -/

section Vars

variable {S : Set ℕ}

/-- A variable inside a block of slots that all lie in `S` lies in `S`. -/
theorem mem_of_slots {n N x : ℕ} (hS : ∀ i < N, n + i ∈ S) (h₁ : n ≤ x) (h₂ : x < n + N) :
    x ∈ S := by
  simpa [Nat.add_sub_cancel' h₁] using hS (x - n) (by omega)

/-- fpmul's stages take its `numAllocStep` slots in all. -/
theorem numAllocStep_fpMul_eq (w k : ℕ) :
    fpMul.numAllocStep w k = 3 * (k * w) + (2 * k - 1) + (k + k * w) + (k + k * w) +
      (2 * k - 1) + (if 2 * k - 1 = 0 then 0
        else (2 * k - 1 - 1) * (1 + (w + Nat.clog 2 (2 * k - 1) + 2))) + k * (w + 3) := by
  rcases k with _ | k
  · simp [fpMul.numAllocStep]
  · have h₁ : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h₂ : 2 * (k + 1) - 2 = 2 * k := by omega
    have h₃ : 8 * (k + 1) - 4 = 8 * k + 4 := by omega
    simp only [fpMul.numAllocStep, num2bits.numAllocStep, isZero.numAllocStep, h₁, h₂, h₃,
      Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
    ring

/-- isZero's output reads only its slot `n + 1`. -/
theorem spec_isZero_output_vars (cs : Array ExprRef) (n : ℕ) (e : ExprRef) (σ : HashConsSt p)
    (hn1 : n + 1 ∈ S) : MonotonicSpec (isZero cs n e) σ fun σ' res ↦ VarsIn σ' res.1 S := by
  unfold isZero
  refine (MonotonicSpec.of_wellFormed wellFormed_mkVar).bind fun σ₁ _ hx₁ _ ↦ ?_
  refine (spec_mkVar_vars hn1 σ₁).bind fun σ₂ o hx₂ ho ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_mkConstant).bind fun σ₃ _ hx₃ _ ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun σ₄ _ hx₄ _ ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun σ₅ _ hx₅ _ ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_mkSub).bind fun σ₆ _ hx₆ _ ↦ ?_
  refine (MonotonicSpec.of_wellFormed wellFormed_mkMul).bind fun σ₇ _ hx₇ _ ↦ ?_
  exact .pure (by heap_mono)

/-- `allocUnchecked`'s variables read only its slots. -/
theorem spec_allocUnchecked_vars (n m : ℕ) (σ : HashConsSt p) (hS : ∀ i < m, n + i ∈ S) :
    MonotonicSpec (allocUnchecked (p := p) n m) σ fun σ' res ↦
      res.2 = n + m ∧ ∀ i : Fin m, VarsIn σ' res.1[i] S := by
  unfold allocUnchecked
  exact (MonotonicSpec.ofFnM (R := fun σ' r _ ↦ VarsIn σ' r S)
    (fun _ _ _ _ hx h ↦ h.mono hx) _ (fun i σ ↦ spec_mkVar_vars (hS i i.isLt) σ) σ).bind
    fun _ _ _ h ↦ .pure ⟨rfl, h⟩

/-- `rangeCheckVec`'s rows read only the values' variables and its slots. -/
theorem spec_rangeCheckVec_vars {k : ℕ} (cs : Array ExprRef) (n w : ℕ) (vec : Vector ExprRef k)
    (σ : HashConsSt p) (hv : ∀ i : Fin k, VarsIn σ vec[i] S) (hS : ∀ i < k * w, n + i ∈ S) :
    MonotonicSpec (rangeCheckVec cs n w vec) σ fun σ' res ↦ res.2 = n + k * w ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold rangeCheckVec
  have hvl : ∀ e ∈ vec.toList, VarsIn σ e S := fun e he ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact hv ⟨i, by simpa using hi⟩
  rw [← Vector.foldrM_toList]
  refine (MonotonicSpec.foldrM (P := fun σ' e ↦ VarsIn σ' e S)
    (fun σ' (xs : List ExprRef) (res : Array ExprRef × ℕ) ↦ res.2 = n + xs.length * w ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧
        ∀ c ∈ new, VarsIn σ' c {x | x ∈ S ∨ n ≤ x ∧ x < res.2})
    (fun _ _ _ hx h ↦ h.mono hx) (fun e xs res σ₁ he hres ↦ ?step) vec.toList (cs, n) σ
    hvl ⟨by simp, #[], by simp, by simp⟩).imp fun _ res _ h ↦ ?fold
  case step =>
    rcases res with ⟨cs₁, n₁⟩
    obtain ⟨hn₁, new, hcs₁, hnew⟩ := hres
    simp only at hn₁ hcs₁ hnew
    refine ((spec_num2bits_numAlloc cs₁ n₁ w e σ₁).and
      (spec_num2bits_vars (S := {x | x ∈ S ∨ n ≤ x ∧ x < n₁ + w}) cs₁ n₁ w σ₁
        (he.subset fun x hx ↦ Or.inl hx) fun i hi ↦ Or.inr ⟨by omega, by omega⟩)).bind
      fun σ₂ res hx₂ h ↦ ?_
    rcases res with ⟨_, cs₂, n₂⟩
    obtain ⟨hn₂, new₂, hcs₂, hnew₂⟩ := h
    simp only at hn₂ hcs₂
    subst hn₂ hcs₂
    refine .pure ⟨by rw [hn₁, List.length_cons]; ring, new ++ new₂,
      by rw [hcs₁, Array.append_assoc], fun c hc ↦ ?_⟩
    rcases Array.mem_append.mp hc with hc | hc
    · exact ((hnew c hc).mono hx₂).subset fun x hx ↦ hx.imp id fun h ↦ ⟨h.1, by omega⟩
    · exact hnew₂ c hc
  case fold =>
    obtain ⟨hn, new, hcs, hnew⟩ := h
    simp only [Vector.length_toList] at hn
    refine ⟨hn, new, hcs, fun c hc ↦ (hnew c hc).subset fun x hx ↦ ?_⟩
    rcases hx with hx | ⟨h₁, h₂⟩
    · exact hx
    · exact mem_of_slots hS h₁ (by omega)

/-- `rangeCheckInputs`' rows read only the limbs' variables and its slots. -/
theorem spec_rangeCheckInputs_vars {k : ℕ} (cs : Array ExprRef) (n w : ℕ)
    (a b p' : Vector ExprRef k) (σ : HashConsSt p) (ha : ∀ i : Fin k, VarsIn σ a[i] S)
    (hb : ∀ i : Fin k, VarsIn σ b[i] S) (hp : ∀ i : Fin k, VarsIn σ p'[i] S)
    (hS : ∀ i < 3 * (k * w), n + i ∈ S) :
    MonotonicSpec (rangeCheckInputs cs n w a b p') σ fun σ' res ↦ res.2 = n + 3 * (k * w) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold rangeCheckInputs
  refine (spec_rangeCheckVec_vars cs n w a σ ha fun i hi ↦ mem_of_slots hS (by omega)
    (by omega)).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨cs₁, n₁⟩
  obtain ⟨hn₁, new₁, hcs₁, hv₁⟩ := h₁
  simp only at hn₁ hcs₁
  refine (spec_rangeCheckVec_vars cs₁ n₁ w b σ₁ (fun i ↦ (hb i).mono hx₁)
    fun i hi ↦ mem_of_slots hS (by omega) (by omega)).bind fun σ₂ r₂ hx₂ h₂ ↦ ?_
  rcases r₂ with ⟨cs₂, n₂⟩
  obtain ⟨hn₂, new₂, hcs₂, hv₂⟩ := h₂
  simp only at hn₂ hcs₂
  refine (spec_rangeCheckVec_vars cs₂ n₂ w p' σ₂ (fun i ↦ (hp i).mono (hx₁.trans hx₂))
    fun i hi ↦ mem_of_slots hS (by omega) (by omega)).bind fun σ₃ r₃ hx₃ h₃ ↦ ?_
  rcases r₃ with ⟨cs₃, n₃⟩
  obtain ⟨hn₃, new₃, hcs₃, hv₃⟩ := h₃
  simp only at hn₃ hcs₃
  refine .pure ⟨by omega, new₁ ++ new₂ ++ new₃,
    by rw [hcs₃, hcs₂, hcs₁]; simp [Array.append_assoc], fun c hc ↦ ?_⟩
  rcases Array.mem_append.mp hc with hc | hc
  · rcases Array.mem_append.mp hc with hc | hc
    · exact (hv₁ c hc).mono (by heap_chain)
    · exact (hv₂ c hc).mono hx₃
  · exact hv₃ c hc

/-- `allocRangeChecked`'s variables and rows read only its slots. -/
theorem spec_allocRangeChecked_vars (cs : Array ExprRef) (n k w : ℕ) (σ : HashConsSt p)
    (hS : ∀ i < k + k * w, n + i ∈ S) :
    MonotonicSpec (allocRangeChecked cs n k w) σ fun σ' res ↦ res.2.2 = n + k + k * w ∧
      (∀ i : Fin k, VarsIn σ' res.1[i] S) ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold allocRangeChecked
  refine (spec_allocUnchecked_vars n k σ fun i hi ↦ hS i (by omega)).bind
    fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨v, n₁⟩
  obtain ⟨hn₁, hv⟩ := h₁
  simp only at hn₁ hv
  subst hn₁
  refine (spec_rangeCheckVec_vars cs (n + k) w v σ₁ hv fun i hi ↦
    mem_of_slots hS (by omega) (by omega)).bind fun σ₂ r₂ hx₂ h₂ ↦ ?_
  rcases r₂ with ⟨cs₂, n₂⟩
  obtain ⟨hn₂, new, hcs₂, hv₂⟩ := h₂
  exact .pure ⟨hn₂, fun i ↦ (hv i).mono hx₂, new, hcs₂, hv₂⟩

/-- `evalPoly` reads only the coefficients' variables. -/
theorem spec_evalPoly_vars {k : ℕ} (coeffs : Vector ExprRef k) (x : ZMod p) (σ : HashConsSt p)
    (hc : ∀ i : Fin k, VarsIn σ coeffs[i] S) :
    MonotonicSpec (evalPoly coeffs x) σ fun σ' r ↦ VarsIn σ' r S := by
  unfold evalPoly
  refine (spec_mkConstant_vars (S := S) 0 σ).bind fun σ₁ z hx₁ hz ↦ ?_
  exact MonotonicSpec.foldrM (P := fun σ' i ↦ VarsIn σ' coeffs[i] S)
    (fun σ' (_ : List (Fin k)) r ↦ VarsIn σ' r S)
    (fun _ _ _ hx h ↦ h.mono hx)
    (fun i is acc σ₂ hi hacc ↦ (spec_mkConstant_vars (S := S) _ σ₂).bind fun σ₃ c hx₃ hc ↦
      (spec_mkMul_vars (by heap_mono) hc).bind fun σ₄ t hx₄ ht ↦
        spec_mkAdd_vars (by heap_mono) ht)
    _ z σ₁ (fun i _ ↦ (hc i).mono hx₁) hz

/-- `polyMult`'s variables and rows read only the limbs' variables and its slots. -/
theorem spec_polyMult_vars {k : ℕ} (cs : Array ExprRef) (n : ℕ) (a b : Vector ExprRef k)
    (σ : HashConsSt p) (ha : ∀ i : Fin k, VarsIn σ a[i] S) (hb : ∀ i : Fin k, VarsIn σ b[i] S)
    (hS : ∀ i < 2 * k - 1, n + i ∈ S) :
    MonotonicSpec (polyMult cs n a b) σ fun σ' res ↦ res.2.2 = n + (2 * k - 1) ∧
      (∀ i : Fin (2 * k - 1), VarsIn σ' res.1[i] S) ∧
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold polyMult assertPolyEqProd
  refine (spec_allocUnchecked_vars n (2 * k - 1) σ hS).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨ab, n₁⟩
  obtain ⟨hn₁, hab⟩ := h₁
  simp only at hn₁ hab
  subst hn₁
  dsimp only
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  refine MonotonicSpec.bind (Q := fun σ' (rows : Array ExprRef) ↦
      (∀ i : Fin (2 * k - 1), VarsIn σ' ab[i] S) ∧
      List.Forall₂ (fun r (_ : ℕ) ↦ VarsIn σ' r S) rows.toList (List.range (2 * k - 1)))
    ((MonotonicSpec.map (MonotonicSpec.mapM
      (P := fun σ' (_ : ℕ) ↦ (∀ i : Fin k, VarsIn σ' a[i] S) ∧
        (∀ i : Fin k, VarsIn σ' b[i] S) ∧ ∀ i : Fin (2 * k - 1), VarsIn σ' ab[i] S)
      (R := fun σ' r (_ : ℕ) ↦ VarsIn σ' r S)
      (fun _ _ _ hx h ↦ ⟨fun i ↦ (h.1 i).mono hx, fun i ↦ (h.2.1 i).mono hx,
        fun i ↦ (h.2.2 i).mono hx⟩)
      (fun _ _ _ _ hx h ↦ h.mono hx) (fun x σ₂ h ↦ ?_) (List.range (2 * k - 1)) σ₁
      fun _ _ ↦ ⟨fun i ↦ (ha i).mono hx₁, fun i ↦ (hb i).mono hx₁, hab⟩)).imp
      fun σ' rows hx h ↦ ⟨fun i ↦ (hab i).mono hx, h⟩) fun σ₃ rows hx₃ h₃ ↦ ?_
  · obtain ⟨ha₂, hb₂, hab₂⟩ := h
    refine (spec_evalPoly_vars a (x : ZMod p) σ₂ ha₂).bind fun σ₃ e₁ hx₃ h₁ ↦ ?_
    refine (spec_evalPoly_vars b (x : ZMod p) σ₃ fun i ↦ (hb₂ i).mono hx₃).bind
      fun σ₄ e₂ hx₄ h₂ ↦ ?_
    refine (spec_mkMul_vars (by heap_mono) h₂).bind fun σ₅ m hx₅ hm ↦ ?_
    refine (spec_evalPoly_vars ab (x : ZMod p) σ₅ fun i ↦
      (hab₂ i).mono (hx₃.trans (hx₄.trans hx₅))).bind fun σ₆ e₃ hx₆ h₃ ↦ ?_
    exact spec_mkSub_vars (by heap_mono) h₃
  · refine .pure ⟨rfl, h₃.1, rows, rfl, fun c hc ↦ ?_⟩
    exact (forall₂_left_mem h₃.2 c (Array.mem_def.mp hc)).choose_spec

/-- inner's rows read only the variables of its five polynomials. -/
theorem spec_inner_vars {k : ℕ} (cs : Array ExprRef) (ab t : Vector ExprRef (2 * k - 1))
    (p' q r : Vector ExprRef k) (σ : HashConsSt p)
    (hab : ∀ i : Fin (2 * k - 1), VarsIn σ ab[i] S) (ht : ∀ i : Fin (2 * k - 1), VarsIn σ t[i] S)
    (hp : ∀ i : Fin k, VarsIn σ p'[i] S) (hq : ∀ i : Fin k, VarsIn σ q[i] S)
    (hr : ∀ i : Fin k, VarsIn σ r[i] S) :
    MonotonicSpec (ConstraintSystem.inner cs ab t p' q r) σ fun σ' res ↦
      ∃ new : Array ExprRef, res = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold ConstraintSystem.inner
  refine MonotonicSpec.foldrM
    (P := fun σ' (_ : ℕ) ↦ (∀ i : Fin (2 * k - 1), VarsIn σ' ab[i] S) ∧
      (∀ i : Fin (2 * k - 1), VarsIn σ' t[i] S) ∧ (∀ i : Fin k, VarsIn σ' p'[i] S) ∧
      (∀ i : Fin k, VarsIn σ' q[i] S) ∧ ∀ i : Fin k, VarsIn σ' r[i] S)
    (fun σ' (_ : List ℕ) res ↦ ∃ new : Array ExprRef, res = cs ++ new ∧
      ∀ c ∈ new, VarsIn σ' c S)
    (fun _ _ _ hx h ↦ ⟨fun i ↦ (h.1 i).mono hx, fun i ↦ (h.2.1 i).mono hx,
      fun i ↦ (h.2.2.1 i).mono hx, fun i ↦ (h.2.2.2.1 i).mono hx, fun i ↦ (h.2.2.2.2 i).mono hx⟩)
    (fun x xs res σ₂ hP hres ↦ ?_) _ cs σ (fun _ _ ↦ ⟨hab, ht, hp, hq, hr⟩)
    ⟨#[], by simp, by simp⟩
  obtain ⟨hab₂, ht₂, hp₂, hq₂, hr₂⟩ := hP
  obtain ⟨new, hcs, hnew⟩ := hres
  refine (spec_evalPoly_vars p' (x : ZMod p) σ₂ hp₂).bind fun σ₃ e₁ hx₃ h₁ ↦ ?_
  refine (spec_evalPoly_vars q (x : ZMod p) σ₃ fun i ↦ (hq₂ i).mono hx₃).bind
    fun σ₄ e₂ hx₄ h₂ ↦ ?_
  refine (spec_mkMul_vars (by heap_mono) h₂).bind fun σ₅ m hx₅ hm ↦ ?_
  refine (spec_evalPoly_vars r (x : ZMod p) σ₅ fun i ↦ (hr₂ i).mono (by heap_chain)).bind
    fun σ₆ e₃ hx₆ h₃ ↦ ?_
  refine (spec_mkAdd_vars (by heap_mono) h₃).bind fun σ₇ s hx₇ hs ↦ ?_
  refine (spec_evalPoly_vars ab (x : ZMod p) σ₇ fun i ↦ (hab₂ i).mono (by heap_chain)).bind
    fun σ₈ e₄ hx₈ h₄ ↦ ?_
  refine (spec_mkSub_vars h₄ (by heap_mono)).bind fun σ₉ d hx₉ hd ↦ ?_
  refine (spec_evalPoly_vars t (x : ZMod p) σ₉ fun i ↦ (ht₂ i).mono (by heap_chain)).bind
    fun σ₁₀ e₅ hx₁₀ h₅ ↦ ?_
  refine (spec_mkSub_vars h₅ (by heap_mono)).bind fun σ₁₁ row hx₁₁ hrow ↦ .pure ?_
  refine ⟨new.push row, by rw [hcs, Array.append_push], fun c hc ↦ ?_⟩
  rcases Array.mem_push.mp hc with hc | rfl
  · exact (hnew c hc).mono (by heap_chain)
  · exact hrow

/-- `check_carry_zero`'s rows read only the limbs' variables and its slots. -/
theorem spec_check_carry_zero_vars {n : ℕ} (cs : Array ExprRef) (nc w : ℕ) (t : Vector ExprRef n)
    (σ : HashConsSt p) (ht : ∀ i : Fin n, VarsIn σ t[i] S)
    (hS : ∀ i < (if n = 0 then 0 else (n - 1) * (1 + (w + Nat.clog 2 n + 2))), nc + i ∈ S) :
    MonotonicSpec (check_carry_zero cs nc w t) σ fun σ' res ↦
      res.2 = nc + (if n = 0 then 0 else (n - 1) * (1 + (w + Nat.clog 2 n + 2))) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold check_carry_zero
  split
  · exact .pure ⟨by simp, #[], by simp, by simp⟩
  rename_i hn
  rw [if_neg hn, Nat.mul_add, Nat.mul_one] at hS
  refine (spec_allocUnchecked_vars nc (n - 1) σ fun i hi ↦ hS i (by omega)).bind
    fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨carry, n₁⟩
  obtain ⟨hn₁, hcar⟩ := h₁
  simp only at hn₁ hcar
  subst hn₁
  dsimp only
  refine MonotonicSpec.bind (Q := fun σ' (res : Array ExprRef × ℕ) ↦
      ((∀ i : Fin n, VarsIn σ' t[i] S) ∧ ∀ i : Fin (n - 1), VarsIn σ' carry[i] S) ∧
      res.2 = nc + (n - 1) + (n - 1) * (w + Nat.clog 2 n + 2) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S)
    ((MonotonicSpec.foldrM
      (P := fun σ' (_ : Fin (n - 1)) ↦ (∀ i : Fin n, VarsIn σ' t[i] S) ∧
        ∀ i : Fin (n - 1), VarsIn σ' carry[i] S)
      (fun σ' (is : List (Fin (n - 1))) (res : Array ExprRef × ℕ) ↦
        res.2 = nc + (n - 1) + is.length * (w + Nat.clog 2 n + 2) ∧
        ∃ new : Array ExprRef, res.1 = cs ++ new ∧
          ∀ c ∈ new, VarsIn σ' c {x | x ∈ S ∨ nc + (n - 1) ≤ x ∧ x < res.2})
      (fun _ _ _ hx h ↦ ⟨fun i ↦ (h.1 i).mono hx, fun i ↦ (h.2 i).mono hx⟩)
      (fun i is res σ₂ hP hres ↦ ?step) (List.finRange (n - 1)) (cs, nc + (n - 1)) σ₁
      (fun _ _ ↦ ⟨fun i ↦ (ht i).mono hx₁, hcar⟩) ⟨by simp, #[], by simp, by simp⟩).imp
      fun σ' res hx h ↦ ⟨⟨fun i ↦ (ht i).mono (hx₁.trans hx), fun i ↦ (hcar i).mono hx⟩,
        by simpa using h.1, ?fold⟩) fun σ₃ r₃ hx₃ h₃ ↦ ?ovf
  case step =>
    rcases res with ⟨cs₂, n₂⟩
    obtain ⟨ht₂, hcar₂⟩ := hP
    obtain ⟨hn₂, new, hcs₂, hnew⟩ := hres
    simp only at hn₂ hcs₂ hnew
    dsimp only
    refine MonotonicSpec.dite_bind (Q := fun σ' e ↦ VarsIn σ' e S)
      (fun h ↦ .pure (ht₂ ⟨i, by omega⟩))
      (fun h ↦ spec_mkAdd_vars (ht₂ ⟨i, by omega⟩) (hcar₂ _))
      fun σ₄ e hx₄ he ↦ ?_
    refine (spec_mkConstant_vars (S := S) (2 ^ w) σ₄).bind fun σ₅ c hx₅ hc ↦ ?_
    refine (spec_mkMul_vars hc ((hcar₂ i).mono (by heap_chain))).bind fun σ₆ m hx₆ hm ↦ ?_
    refine (spec_mkSub_vars (by heap_mono) hm).bind fun σ₇ row hx₇ hrow ↦ ?_
    refine (spec_mkConstant_vars (S := S) ((n : ZMod p) * 2 ^ (w + 1)) σ₇).bind
      fun σ₈ c' hx₈ hc' ↦ ?_
    refine (spec_mkAdd_vars ((hcar₂ i).mono (by heap_chain)) hc').bind fun σ₉ ex hx₉ hex ↦ ?_
    refine ((spec_num2bits_numAlloc (cs₂.push row) n₂ (w + Nat.clog 2 n + 2) ex σ₉).and
      (spec_num2bits_vars (S := {x | x ∈ S ∨ nc + (n - 1) ≤ x ∧ x < n₂ + (w + Nat.clog 2 n + 2)})
        (cs₂.push row) n₂ (w + Nat.clog 2 n + 2) σ₉ (hex.subset fun x hx ↦ Or.inl hx)
        fun j hj ↦ Or.inr ⟨by omega, by omega⟩)).bind fun σ₁₀ r hx₁₀ hr ↦ ?_
    rcases r with ⟨_, cs₃, n₃⟩
    obtain ⟨hn₃, new₃, hcs₃, hnew₃⟩ := hr
    simp only at hn₃ hcs₃
    subst hn₃ hcs₃
    refine .pure ⟨by rw [hn₂, List.length_cons]; ring, new.push row ++ new₃,
      by rw [hcs₂]; simp only [Array.push_eq_append, Array.append_assoc], fun c hc ↦ ?_⟩
    dsimp only
    rcases Array.mem_append.mp hc with hc | hc
    · rcases Array.mem_push.mp hc with hc | rfl
      · exact ((hnew c hc).mono (by heap_chain)).subset fun x hx ↦
          hx.imp id fun h ↦ ⟨h.1, by omega⟩
      · exact (hrow.mono (by heap_chain)).subset fun x hx ↦ Or.inl hx
    · exact hnew₃ c hc
  case fold =>
    obtain ⟨hn, new, hcs, hnew⟩ := h
    simp only [List.length_finRange] at hn
    refine ⟨new, hcs, fun c hc ↦ (hnew c hc).subset fun x hx ↦ ?_⟩
    rcases hx with hx | ⟨h₁, h₂⟩
    · exact hx
    · exact mem_of_slots hS (by omega) (by omega)
  case ovf =>
    rcases r₃ with ⟨cs₃, n₃⟩
    obtain ⟨⟨ht₃, hcar₃⟩, hn₃, new, hcs₃, hnew⟩ := h₃
    simp only at hn₃ hcs₃
    dsimp only
    refine MonotonicSpec.dite_bind (Q := fun σ' x ↦ VarsIn σ' x S)
      (fun h ↦ spec_mkConstant_vars 0 σ₃)
      (fun h ↦ .pure (hcar₃ ⟨n - 2, by omega⟩))
      fun σ₄ x hx₄ hxv ↦ ?_
    refine (spec_mkAdd_vars ((ht₃ ⟨n - 1, by omega⟩).mono hx₄) hxv).bind
      fun σ₅ o hx₅ ho ↦ .pure ?_
    refine ⟨by rw [hn₃]; dsimp only; ring, new.push o,
      by rw [hcs₃]; simp only [Array.push_eq_append, Array.append_assoc], fun c hc ↦ ?_⟩
    rcases Array.mem_push.mp hc with hc | rfl
    · exact (hnew c hc).mono (hx₄.trans hx₅)
    · exact ho

/-- `mkNot` reads only the variables of its operand. -/
theorem spec_mkNot_vars {a : ExprRef} (σ : HashConsSt p) (ha : VarsIn σ a S) :
    MonotonicSpec (mkNot a) σ fun σ' r ↦ VarsIn σ' r S := by
  unfold mkNot
  exact (spec_mkConstant_vars (S := S) 1 σ).bind fun σ₁ c hx₁ hc ↦
    spec_mkSub_vars hc (by heap_mono)

/-- `mkOr` reads only the variables of its operands. -/
theorem spec_mkOr_vars {a b : ExprRef} (σ : HashConsSt p) (ha : VarsIn σ a S)
    (hb : VarsIn σ b S) : MonotonicSpec (mkOr a b) σ fun σ' r ↦ VarsIn σ' r S := by
  unfold mkOr
  refine (spec_mkAdd_vars ha hb).bind fun σ₁ s hx₁ hs ↦ ?_
  refine (spec_mkMul_vars (by heap_mono) (by heap_mono)).bind fun σ₂ m hx₂ hm ↦ ?_
  exact spec_mkSub_vars (by heap_mono) hm

/-- `check_lt_impl`'s rows read only the flag's and limbs' variables, its slots and its flags. -/
theorem spec_check_lt_impl_vars (w : ℕ) :
    ∀ {k : ℕ} (cs : Array ExprRef) (n s : ℕ) (isLt : ExprRef) (a b : Vector ExprRef k)
      (σ : HashConsSt p), VarsIn σ isLt S → (∀ i : Fin k, VarsIn σ a[i] S) →
      (∀ i : Fin k, VarsIn σ b[i] S) →
      (∀ i < k * (w + 2), n + i ∈ S) → (∀ i < k, s + i ∈ S) →
      MonotonicSpec (check_lt_impl cs n w s isLt a b) σ fun σ' res ↦ res.2 = n + k * (w + 2) ∧
        ∃ new : Array ExprRef, res.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S
  | 0, cs, n, s, isLt, a, b, σ, hL, _, _, _, _ => by
    unfold check_lt_impl
    refine (spec_mkConstant_vars (S := S) 1 σ).bind fun σ₁ c hx₁ hc ↦ ?_
    refine (spec_mkSub_vars (by heap_mono) hc).bind fun σ₂ d hx₂ hd ↦ ?_
    exact .pure ⟨by simp, #[d], by simp only [Array.push_eq_append], by simpa using hd⟩
  | k + 1, cs, n, s, isLt, a, b, σ, hL, ha, hb, hS, hs => by
    rw [add_one_mul] at hS
    unfold check_lt_impl
    dsimp only
    refine (spec_mkConstant_vars (S := S) 1 σ).bind fun σ₁ c1 hx₁ hc1 ↦ ?_
    refine (spec_mkSub_vars hc1 (by heap_mono)).bind fun σ₂ s1 hx₂ hs1 ↦ ?_
    refine (spec_mkSub_vars ((ha (Fin.last k)).mono (by heap_chain))
      ((hb (Fin.last k)).mono (by heap_chain))).bind fun σ₃ d hx₃ hd ↦ ?_
    refine (spec_mkConstant_vars (S := S) ((2 ^ w : ZMod p) - 1) σ₃).bind
      fun σ₄ c2 hx₄ hc2 ↦ ?_
    refine (spec_mkAdd_vars (by heap_mono) hc2).bind fun σ₅ ad hx₅ had ↦ ?_
    refine (spec_mkMul_vars (by heap_mono) had).bind fun σ₆ e hx₆ he ↦ ?_
    refine ((spec_num2bits_numAlloc cs n w e σ₆).and (spec_num2bits_vars cs n w σ₆ he
      fun i hi ↦ hS i (by omega))).bind fun σ₇ r1 hx₇ h1 ↦ ?_
    rcases r1 with ⟨_, cs1, n1⟩
    obtain ⟨hn1, new1, hcs1, hv1⟩ := h1
    simp only at hn1 hcs1
    subst hn1 hcs1
    refine (spec_mkSub_vars ((ha (Fin.last k)).mono (by heap_chain))
      ((hb (Fin.last k)).mono (by heap_chain))).bind fun σ₈ d2 hx₈ hd2 ↦ ?_
    refine (((spec_isZero_numAlloc (cs ++ new1) (n + w) d2 σ₈).and
      (spec_isZero_output_vars (cs ++ new1) (n + w) d2 σ₈
        (mem_of_slots hS (by omega) (by omega)))).and
      (spec_isZero_vars (cs ++ new1) (n + w) σ₈ hd2 (mem_of_slots hS (by omega) (by omega))
        (mem_of_slots hS (by omega) (by omega)))).bind fun σ₉ r2 hx₉ h2 ↦ ?_
    rcases r2 with ⟨isz, cs2, n2⟩
    obtain ⟨⟨hn2, ho⟩, new2, hcs2, hv2⟩ := h2
    simp only at hn2 ho hcs2
    subst hn2 hcs2
    refine (spec_mkNot_vars σ₉ ho).bind fun σ₁₀ nt hx₁₀ hnt ↦ ?_
    refine (spec_mkOr_vars σ₁₀ (hL.mono (by heap_chain)) hnt).bind fun σ₁₁ l' hx₁₁ hl' ↦ ?_
    refine (spec_mkVar_vars (by simpa using hs 0 (by omega)) σ₁₁).bind
      fun σ₁₂ v hx₁₂ hv ↦ ?_
    refine (spec_mkSub_vars hv (by heap_mono)).bind fun σ₁₃ sh hx₁₃ hsh ↦ ?_
    refine (spec_check_lt_impl_vars w _ _ _ _ _ _ σ₁₃ (hv.mono hx₁₃)
      (fun i ↦ by simpa using (ha i.castSucc).mono (by heap_chain))
      (fun i ↦ by simpa using (hb i.castSucc).mono (by heap_chain))
      (fun i hi ↦ mem_of_slots hS (by dsimp only; omega) (by dsimp only; omega))
      (fun i hi ↦ mem_of_slots hs (by omega) (by omega))).imp
      fun σ' res hx' ⟨hn3, new3, hcs3, hv3⟩ ↦
        ⟨by rw [hn3]; ring, new1 ++ new2 ++ #[sh] ++ new3, ?_, ?_⟩
    · rw [hcs3]
      simp only [Array.append_assoc, Array.push_eq_append]
    · intro c hc
      rcases Array.mem_append.mp hc with hc | hc
      · rcases Array.mem_append.mp hc with hc | hc
        · rcases Array.mem_append.mp hc with hc | hc
          · exact (hv1 c hc).mono (by heap_chain)
          · exact (hv2 c hc).mono (by heap_chain)
        · obtain rfl : c = sh := by simpa using hc
          exact hsh.mono hx'
      · exact hv3 c hc

/-- `check_lt`'s rows read only the limbs' variables and its slots. -/
theorem spec_check_lt_vars {k : ℕ} (cs : Array ExprRef) (n w : ℕ) (a b : Vector ExprRef k)
    (σ : HashConsSt p) (ha : ∀ i : Fin k, VarsIn σ a[i] S) (hb : ∀ i : Fin k, VarsIn σ b[i] S)
    (hS : ∀ i < k * (w + 3), n + i ∈ S) :
    MonotonicSpec (check_lt cs n w a b) σ fun σ' res ↦ res.2 = n + k * (w + 3) ∧
      ∃ new : Array ExprRef, res.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold check_lt
  rw [show k * (w + 3) = k * (w + 2) + k by ring] at hS
  refine (spec_mkConstant_vars (S := S) 0 σ).bind fun σ₁ z hx₁ hz ↦ ?_
  refine (spec_check_lt_impl_vars w cs n _ z a b σ₁ hz (fun i ↦ (ha i).mono hx₁)
    (fun i ↦ (hb i).mono hx₁) (fun i hi ↦ hS i (by omega))
    fun i hi ↦ mem_of_slots hS (by simp only [num2bits.numAllocStep, isZero.numAllocStep]; omega)
      (by simp only [num2bits.numAllocStep, isZero.numAllocStep]; omega)).bind
    fun σ₂ res _ h ↦ ?_
  rcases res with ⟨cs', n'⟩
  obtain ⟨hn', new, hcs', hv⟩ := h
  exact .pure ⟨by simp only at hn' ⊢; rw [hn']; ring, new, hcs', hv⟩

/-- `fpMul_impl`'s rows read only the limbs' variables and its slots. -/
theorem spec_fpMul_impl_vars (n w k : ℕ) (a b p' : Vector ExprRef k) (σ : HashConsSt p)
    (ha : ∀ i : Fin k, VarsIn σ a[i] S) (hb : ∀ i : Fin k, VarsIn σ b[i] S)
    (hp : ∀ i : Fin k, VarsIn σ p'[i] S)
    (hS : ∀ i < fpMul.numAllocStep w k, n + i ∈ S) :
    MonotonicSpec (fpMul_impl n w k a b p') σ fun σ' res ↦ ∀ c ∈ res.2.1, VarsIn σ' c S := by
  rw [numAllocStep_fpMul_eq] at hS
  generalize hC : (if 2 * k - 1 = 0 then 0
    else (2 * k - 1 - 1) * (1 + (w + Nat.clog 2 (2 * k - 1) + 2))) = C at hS
  unfold fpMul_impl
  refine (spec_rangeCheckInputs_vars #[] n w a b p' σ ha hb hp fun i hi ↦
    mem_of_slots hS (by omega) (by omega)).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨cs₁, n₁⟩
  obtain ⟨hn₁, new₁, hcs₁, hv₁⟩ := h₁
  simp only [Array.empty_append] at hn₁ hcs₁
  subst n₁ cs₁
  dsimp only
  refine (spec_polyMult_vars new₁ _ a b σ₁ (fun i ↦ (ha i).mono hx₁) (fun i ↦ (hb i).mono hx₁)
    fun i hi ↦ mem_of_slots hS (by omega) (by omega)).bind fun σ₂ r₂ hx₂ h₂ ↦ ?_
  rcases r₂ with ⟨ab, cs₂, n₂⟩
  obtain ⟨hn₂, hab, new₂, hcs₂, hv₂⟩ := h₂
  simp only at hn₂ hab hcs₂
  subst hn₂ hcs₂
  dsimp only
  refine (spec_allocRangeChecked_vars _ _ k w σ₂ fun i hi ↦
    mem_of_slots hS (by omega) (by omega)).bind fun σ₃ r₃ hx₃ h₃ ↦ ?_
  rcases r₃ with ⟨q, cs₃, n₃⟩
  obtain ⟨hn₃, hq, new₃, hcs₃, hv₃⟩ := h₃
  simp only at hn₃ hq hcs₃
  subst hn₃ hcs₃
  dsimp only
  refine (spec_allocRangeChecked_vars _ _ k w σ₃ fun i hi ↦
    mem_of_slots hS (by omega) (by omega)).bind fun σ₄ r₄ hx₄ h₄ ↦ ?_
  rcases r₄ with ⟨r, cs₄, n₄⟩
  obtain ⟨hn₄, hr, new₄, hcs₄, hv₄⟩ := h₄
  simp only at hn₄ hr hcs₄
  subst hn₄ hcs₄
  dsimp only
  refine (spec_allocUnchecked_vars _ (2 * k - 1) σ₄ fun i hi ↦
    mem_of_slots hS (by omega) (by omega)).bind fun σ₅ r₅ hx₅ h₅ ↦ ?_
  rcases r₅ with ⟨t, n₅⟩
  obtain ⟨hn₅, ht⟩ := h₅
  simp only at hn₅ ht
  subst hn₅
  dsimp only
  refine (spec_inner_vars _ ab t p' q r σ₅ (fun i ↦ (hab i).mono (by heap_chain)) ht
    (fun i ↦ (hp i).mono (by heap_chain)) (fun i ↦ (hq i).mono (by heap_chain))
    (fun i ↦ (hr i).mono hx₅)).bind fun σ₆ cs₆ hx₆ h₆ ↦ ?_
  obtain ⟨new₆, hcs₆, hv₆⟩ := h₆
  subst hcs₆
  refine (spec_check_carry_zero_vars _ _ w t σ₆ (fun i ↦ (ht i).mono hx₆) fun i hi ↦
    mem_of_slots hS (by omega) (by rw [hC] at hi; omega)).bind fun σ₇ r₇ hx₇ h₇ ↦ ?_
  rcases r₇ with ⟨cs₇, n₇⟩
  obtain ⟨hn₇, new₇, hcs₇, hv₇⟩ := h₇
  simp only at hn₇ hcs₇
  rw [hC] at hn₇
  subst hn₇ hcs₇
  dsimp only
  refine (spec_check_lt_vars _ _ w r p' σ₇ (fun i ↦ (hr i).mono (by heap_chain))
    (fun i ↦ (hp i).mono (by heap_chain)) fun i hi ↦
      mem_of_slots hS (by omega) (by omega)).bind fun σ₈ r₈ hx₈ h₈ ↦ ?_
  rcases r₈ with ⟨cs₈, n₈⟩
  obtain ⟨hn₈, new₈, hcs₈, hv₈⟩ := h₈
  simp only at hn₈ hcs₈
  subst hcs₈
  refine .pure fun c hc ↦ ?_
  simp only [Array.mem_append] at hc
  rcases hc with (((((hc | hc) | hc) | hc) | hc) | hc) | hc
  · exact (hv₁ c hc).mono (by heap_chain)
  · exact (hv₂ c hc).mono (by heap_chain)
  · exact (hv₃ c hc).mono (by heap_chain)
  · exact (hv₄ c hc).mono (by heap_chain)
  · exact (hv₆ c hc).mono (by heap_chain)
  · exact (hv₇ c hc).mono hx₈
  · exact hv₈ c hc

/-- fpmul's rows read only the limbs' variables and its slots, and the false rows read none. -/
theorem spec_fpMul_vars (cs : Array ExprRef) (n w k : ℕ) (a b p' : Vector ExprRef k)
    (σ : HashConsSt p) (ha : ∀ i : Fin k, VarsIn σ a[i] S) (hb : ∀ i : Fin k, VarsIn σ b[i] S)
    (hp : ∀ i : Fin k, VarsIn σ p'[i] S) (hS : ∀ i < fpMul.numAllocStep w k, n + i ∈ S) :
    MonotonicSpec (ConstraintSystem.fpMul cs n w k a b p') σ fun σ' res ↦
      ∃ new : Array ExprRef, res.2.1 = cs ++ new ∧ ∀ c ∈ new, VarsIn σ' c S := by
  unfold ConstraintSystem.fpMul
  refine (spec_fpMul_impl_vars n w k a b p' σ ha hb hp hS).bind fun σ₁ r₁ hx₁ h₁ ↦ ?_
  rcases r₁ with ⟨r, rows, n₁⟩
  dsimp only at h₁ ⊢
  split
  · exact .pure ⟨rows, rfl, h₁⟩
  · refine (spec_mkConstant_vars (S := S) 1 σ₁).bind fun σ₂ one hx₂ hone ↦
      .pure ⟨rows.map fun _ ↦ one, rfl, fun c hc ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hc
    exact hone

end Vars

end Clap.SoundComplete
