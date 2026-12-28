import Clap.SoundComplete.Stages.Forms
import Clap.SoundComplete.Stages.LoweringShapes
import Clap.Compiler.Opt.Poly4

/-! Algebraic evaluation, boolean clamping, substitution and validation lemmas for `Poly4`. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Monomial evaluation -/

/-- Monomial evaluation is the product of wire values. -/
theorem eval_monom_eq_prod [Fact p.Prime] (w : ℕ → ZMod p) :
    ∀ m : Opt.Monom, Opt.Monom.eval w m = (m.map w).prod
  | [] => rfl
  | i :: rest => by
    simp only [Opt.Monom.eval, List.map_cons, List.prod_cons, eval_monom_eq_prod w rest]

/-- Permuted monomials have the same value. -/
theorem eval_monom_perm [Fact p.Prime] (w : ℕ → ZMod p) {m₁ m₂ : Opt.Monom} (h : m₁.Perm m₂) :
    Opt.Monom.eval w m₁ = Opt.Monom.eval w m₂ := by
  rw [eval_monom_eq_prod, eval_monom_eq_prod]
  exact (h.map w).prod_eq

/-- Monomial multiplication multiplies values. -/
theorem eval_monom_mul [Fact p.Prime] (w : ℕ → ZMod p) (m₁ m₂ : Opt.Monom) :
    Opt.Monom.eval w (Opt.Monom.mul m₁ m₂) = Opt.Monom.eval w m₁ * Opt.Monom.eval w m₂ := by
  unfold Opt.Monom.mul
  rw [eval_monom_perm w (List.merge_perm_append _), eval_monom_eq_prod, eval_monom_eq_prod,
    eval_monom_eq_prod, List.map_append, List.prod_append]

/-- Monomial evaluation depends only on its wires. -/
theorem eval_monom_update_of_not_mem [Fact p.Prime] (w : ℕ → ZMod p) {y : ℕ} (v : ZMod p) :
    ∀ {m : Opt.Monom}, y ∉ m → Opt.Monom.eval (Function.update w y v) m = Opt.Monom.eval w m
  | [], _ => rfl
  | i :: rest, h => by
    have hi : i ≠ y := fun e ↦ h (e ▸ List.mem_cons_self)
    have hrest : y ∉ rest := fun hm ↦ h (List.mem_cons_of_mem _ hm)
    simp only [Opt.Monom.eval, Function.update_of_ne hi, eval_monom_update_of_not_mem w v hrest]

/-- Collapsing repeated boolean wires keeps a monomial's value. -/
theorem eval_reduceMonom [Fact p.Prime] (w : ℕ → ZMod p) (isBool : ℕ → Bool)
    (hb : ∀ b, isBool b = true → w b * w b = w b) :
    ∀ m : Opt.Monom, Opt.Monom.eval w (Opt.Poly4.reduceMonom isBool m) = Opt.Monom.eval w m
  | [] => by simp [Opt.Poly4.reduceMonom]
  | [_] => by simp [Opt.Poly4.reduceMonom]
  | b₁ :: b₂ :: rest => by
    unfold Opt.Poly4.reduceMonom
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hbool⟩ := h
      rw [eval_reduceMonom w isBool hb (b₁ :: rest)]
      simp only [Opt.Monom.eval, ← mul_assoc, hb b₁ hbool]
    · simp only [Opt.Monom.eval, eval_reduceMonom w isBool hb (b₂ :: rest)]

/-! ### Polynomial evaluation -/

/-- `Poly4.eval` agrees with `termsValue`. -/
theorem eval_poly4_eq_termsValue [Fact p.Prime] (w : ℕ → ZMod p) :
    ∀ f : Opt.Poly4 p, Opt.Poly4.eval w f = termsValue (Opt.Monom.eval w) f
  | [] => rfl
  | (m, c) :: rest => by
    simp only [Opt.Poly4.eval, termsValue_cons, eval_poly4_eq_termsValue w rest]

/-- Canonicalizing a `Poly4` keeps its value. -/
theorem eval_poly4_canonical [Fact p.Prime] (w : ℕ → ZMod p) (f : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.canonical f) = Opt.Poly4.eval w f := by
  rw [eval_poly4_eq_termsValue, eval_poly4_eq_termsValue]
  unfold Opt.Poly4.canonical
  split
  · rfl
  · rw [termsValue_sumSorted, termsValue_perm _ (List.mergeSort_perm _ _)]

/-- Constant polynomial evaluates to its constant. -/
theorem eval_poly4_const [Fact p.Prime] (w : ℕ → ZMod p) (k : ZMod p) :
    Opt.Poly4.eval w (Opt.Poly4.const k) = k := by
  unfold Opt.Poly4.const
  split
  · rename_i h
    exact ((ZMod.val_eq_zero k).mp (beq_iff_eq.mp h)).symm
  · simp [Opt.Poly4.eval, Opt.Monom.eval]

/-- Wire polynomial evaluates to `w i` when `w 0 = 1`. -/
theorem eval_poly4_var [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1) (i : ℕ) :
    Opt.Poly4.eval w (Opt.Poly4.var i) = w i := by
  unfold Opt.Poly4.var
  split
  · rename_i h
    have hi : i = 0 := beq_iff_eq.mp h
    subst hi
    simp [Opt.Poly4.eval, Opt.Monom.eval, h0]
  · simp [Opt.Poly4.eval, Opt.Monom.eval]

/-- Positive wire polynomial evaluates to `w i` unconditionally. -/
theorem eval_poly4_var_pos [Fact p.Prime] (w : ℕ → ZMod p) {i : ℕ} (hi : 0 < i) :
    Opt.Poly4.eval w (Opt.Poly4.var i) = w i := by
  have hne : (i == 0) = false := beq_false_of_ne (Nat.ne_of_gt hi)
  simp [Opt.Poly4.var, hne, Opt.Poly4.eval, Opt.Monom.eval]

/-- `Poly4.add` adds values. -/
theorem eval_poly4_add [Fact p.Prime] (w : ℕ → ZMod p) (f g : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.add f g) = Opt.Poly4.eval w f + Opt.Poly4.eval w g := by
  rw [eval_poly4_eq_termsValue, eval_poly4_eq_termsValue, eval_poly4_eq_termsValue]
  unfold Opt.Poly4.add
  rw [termsValue_sumSorted, termsValue_perm _ (List.merge_perm_append _), termsValue_append]

/-- `Poly4.sub` subtracts values. -/
theorem eval_poly4_sub [Fact p.Prime] (w : ℕ → ZMod p) (f g : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.sub f g) = Opt.Poly4.eval w f - Opt.Poly4.eval w g := by
  unfold Opt.Poly4.sub
  dsimp only
  rw [eval_poly4_add, eval_poly4_eq_termsValue, eval_poly4_eq_termsValue,
    eval_poly4_eq_termsValue,
    termsValue_map_mul (Opt.Monom.eval w) (-1) _ (fun _ _ ↦ by simp), neg_one_mul, sub_eq_add_neg]

/-- `Poly4.scale` multiplies values by `k`. -/
theorem eval_poly4_scale [Fact p.Prime] (w : ℕ → ZMod p) (k : ZMod p) (f : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.scale k f) = k * Opt.Poly4.eval w f := by
  unfold Opt.Poly4.scale
  split
  · rename_i h
    rw [(ZMod.val_eq_zero k).mp (beq_iff_eq.mp h), zero_mul]
    rfl
  · rw [eval_poly4_eq_termsValue, eval_poly4_eq_termsValue]
    exact termsValue_map_mul (Opt.Monom.eval w) k _ (fun _ _ ↦ rfl) f

/-- `Poly4.mulRaw` multiplies values. -/
theorem eval_poly4_mulRaw [Fact p.Prime] (w : ℕ → ZMod p) (f g : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.mulRaw f g) = Opt.Poly4.eval w f * Opt.Poly4.eval w g := by
  unfold Opt.Poly4.mulRaw
  dsimp only
  rw [eval_poly4_canonical, eval_poly4_eq_termsValue, eval_poly4_eq_termsValue,
    eval_poly4_eq_termsValue]
  induction f with
  | nil => simp [termsValue]
  | cons t f ih =>
    obtain ⟨m₁, c₁⟩ := t
    rw [List.flatMap_cons, termsValue_append, ih, termsValue_cons]
    dsimp only
    rw [add_mul]
    congr 1
    clear ih
    induction g with
    | nil => simp [termsValue]
    | cons s g ihg =>
      obtain ⟨m₂, c₂⟩ := s
      rw [List.map_cons, termsValue_cons, termsValue_cons, ihg]
      dsimp only
      rw [eval_monom_mul]
      ring

/-- `Poly4.mul?` multiplies values whenever it succeeds. -/
theorem eval_poly4_mul? [Fact p.Prime] (w : ℕ → ZMod p) {f g h : Opt.Poly4 p}
    (hm : Opt.Poly4.mul? f g = some h) :
    Opt.Poly4.eval w h = Opt.Poly4.eval w f * Opt.Poly4.eval w g := by
  unfold Opt.Poly4.mul? at hm
  split at hm
  · rename_i he
    obtain rfl := Option.some.inj hm
    simp only [Bool.or_eq_true, List.isEmpty_iff] at he
    rcases he with rfl | rfl <;> simp [Opt.Poly4.eval]
  · split at hm
    · cases hm
    · dsimp only at hm
      split at hm
      · obtain rfl := Option.some.inj hm
        exact eval_poly4_mulRaw w f g
      · cases hm

/-- Linear forms keep their value under `ofCoeffs` when `w 0 = 1`. -/
theorem eval_poly4_ofCoeffs [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1) (a : Coefficients p) :
    Opt.Poly4.eval w (Opt.Poly4.ofCoeffs a) = evalCoeffs w a := by
  unfold Opt.Poly4.ofCoeffs
  rw [eval_poly4_canonical, eval_poly4_eq_termsValue, evalCoeffs_eq_termsValue]
  induction a with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨i, c⟩ := t
    rw [List.map_cons, termsValue_cons, termsValue_cons, ih]
    dsimp only
    split
    · rename_i h
      have hi : i = 0 := beq_iff_eq.mp h
      subst hi
      simp [Opt.Monom.eval, h0]
    · simp [Opt.Monom.eval]

/-- Quadratic row polynomial evaluates to `A * B - C` when `w 0 = 1`. -/
theorem eval_poly4_ofQuadratic [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (q : NormalQuadratic p) :
    Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) =
      evalCoeffs w q.A * evalCoeffs w q.B - evalCoeffs w q.C := by
  unfold Opt.Poly4.ofQuadratic
  rw [eval_poly4_sub, eval_poly4_mulRaw, eval_poly4_ofCoeffs h0, eval_poly4_ofCoeffs h0,
    eval_poly4_ofCoeffs h0]

/-! ### Boolean reduction and substitution -/

/-- `reduceBool` keeps a polynomial's value when every marked wire is boolean. -/
theorem eval_reduceBool [Fact p.Prime] (w : ℕ → ZMod p) (isBool : ℕ → Bool)
    (hb : ∀ b, isBool b = true → w b * w b = w b) (f : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.reduceBool isBool f) = Opt.Poly4.eval w f := by
  unfold Opt.Poly4.reduceBool
  rw [eval_poly4_canonical, eval_poly4_eq_termsValue, eval_poly4_eq_termsValue]
  induction f with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨m, c⟩ := t
    rw [List.map_cons, termsValue_cons, termsValue_cons, ih, eval_reduceMonom w isBool hb m]

/-- Any member of a monomial factors out of its value. -/
private theorem eval_monom_mem_factor [Fact p.Prime] (w : ℕ → ZMod p) :
    ∀ {m : Opt.Monom} {v : ℕ}, v ∈ m → ∃ k : ZMod p, Opt.Monom.eval w m = w v * k
  | [], _, hv => nomatch hv
  | x :: xs, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact ⟨Opt.Monom.eval w xs, rfl⟩
    · obtain ⟨k, hk⟩ := eval_monom_mem_factor w hmem
      refine ⟨w x * k, ?_⟩
      simp only [Opt.Monom.eval, hk, mul_left_comm]

/-- A monomial containing two mutually exclusive wires evaluates to zero. -/
theorem eval_monom_eq_zero_of_monomZero [Fact p.Prime] (w : ℕ → ZMod p)
    (isExcl : ℕ → ℕ → Bool) (he : ∀ u v, isExcl u v = true → w u * w v = 0) :
    ∀ {m : Opt.Monom}, Opt.Poly4.monomZero isExcl m = true → Opt.Monom.eval w m = 0
  | [], h => by cases h
  | u :: rest, h => by
    unfold Opt.Poly4.monomZero at h
    rcases Bool.or_eq_true_iff.mp h with hany | hrest
    · obtain ⟨v, hv, huv⟩ := List.any_eq_true.mp hany
      obtain ⟨k, hk⟩ := eval_monom_mem_factor w hv
      simp only [Opt.Monom.eval, hk, ← mul_assoc, he u v huv, zero_mul]
    · simp only [Opt.Monom.eval, eval_monom_eq_zero_of_monomZero w isExcl he hrest, mul_zero]

/-- `reduceEnv` keeps a polynomial's value under sound boolean and exclusion facts. -/
theorem eval_poly4_reduceEnv [Fact p.Prime] (w : ℕ → ZMod p) (isBool : ℕ → Bool)
    (isExcl : ℕ → ℕ → Bool)
    (hb : ∀ b, isBool b = true → w b * w b = w b)
    (he : ∀ u v, isExcl u v = true → w u * w v = 0) (f : Opt.Poly4 p) :
    Opt.Poly4.eval w (Opt.Poly4.reduceEnv isBool isExcl f) = Opt.Poly4.eval w f := by
  unfold Opt.Poly4.reduceEnv
  rw [eval_poly4_canonical, eval_poly4_eq_termsValue, eval_poly4_eq_termsValue]
  induction f with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨m, c⟩ := t
    rw [List.filterMap_cons]
    cases hm : Opt.Poly4.monomZero isExcl m with
    | true =>
      simp only [hm, ↓reduceIte, termsValue_cons, eval_monom_eq_zero_of_monomZero w isExcl he hm,
        mul_zero, zero_add]
      exact ih
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, termsValue_cons, eval_reduceMonom w isBool hb m]
      exact congrArg _ ih

/-- Updating a wire absent from `f` keeps the value of `f`. -/
theorem eval_update_of_not_mentionsVar [Fact p.Prime] (w : ℕ → ZMod p) {y : ℕ} (v : ZMod p) :
    ∀ {f : Opt.Poly4 p}, Opt.Poly4.mentionsVar y f = false →
      Opt.Poly4.eval (Function.update w y v) f = Opt.Poly4.eval w f
  | [], _ => rfl
  | (m, c) :: rest, h => by
    simp only [Opt.Poly4.mentionsVar, List.any_cons, Bool.or_eq_false_iff] at h
    have hm : y ∉ m := fun hy ↦ by
      have hc : m.contains y = true := List.contains_iff_mem.mpr hy
      rw [hc] at h; cases h.1
    simp only [Opt.Poly4.eval, eval_monom_update_of_not_mem w v hm,
      eval_update_of_not_mentionsVar w v h.2]

/-- Substituting `y ↦ P` into a monomial agrees with updating `w` at `y`. -/
theorem eval_substMonom? [Fact p.Prime] (w : ℕ → ZMod p) {y : ℕ} {P : Opt.Poly4 p}
    (hP : Opt.Poly4.mentionsVar y P = false) :
    ∀ {m : Opt.Monom} {g : Opt.Poly4 p}, Opt.Poly4.substMonom? y P m = some g →
      Opt.Poly4.eval w g = Opt.Monom.eval (Function.update w y (Opt.Poly4.eval w P)) m
  | [], g, h => by
    simp only [Opt.Poly4.substMonom?, Option.some.injEq] at h
    subst h
    simp [Opt.Poly4.eval, Opt.Monom.eval]
  | v :: rest, g, h => by
    unfold Opt.Poly4.substMonom? at h
    cases htail : Opt.Poly4.substMonom? y P rest with
    | none => simp [htail] at h
    | some tail =>
      rw [htail] at h
      dsimp only [Bind.bind, Option.bind] at h
      rw [eval_poly4_mul? w h, eval_substMonom? w hP htail]
      simp only [Opt.Monom.eval]
      split
      · rename_i hvy
        have hv : v = y := beq_iff_eq.mp hvy
        subst hv
        rw [Function.update_self]
      · rename_i hvy
        have hv : v ≠ y := fun e ↦ hvy (beq_iff_eq.mpr e)
        simp only [Opt.Poly4.eval, Opt.Monom.eval, mul_one, one_mul, add_zero,
          Function.update_of_ne hv]

/-- Substituting `y ↦ P` into `f` agrees with updating `w` at `y` when `y ∉ P`. -/
theorem eval_substVar? [Fact p.Prime] (w : ℕ → ZMod p) {y : ℕ} {P : Opt.Poly4 p}
    (hP : Opt.Poly4.mentionsVar y P = false) :
    ∀ {f g : Opt.Poly4 p}, Opt.Poly4.substVar? y P f = some g →
      Opt.Poly4.eval w g = Opt.Poly4.eval (Function.update w y (Opt.Poly4.eval w P)) f
  | [], g, h => by
    simp only [Opt.Poly4.substVar?, Option.some.injEq] at h
    subst h
    rfl
  | (m, c) :: rest, g, h => by
    unfold Opt.Poly4.substVar? at h
    cases hpm : Opt.Poly4.substMonom? y P m with
    | none => simp [hpm] at h
    | some pm =>
      cases htail : Opt.Poly4.substVar? y P rest with
      | none => simp [hpm, htail] at h
      | some tail =>
        rw [hpm, htail] at h
        dsimp only [Bind.bind, Option.bind] at h
        split at h
        · obtain rfl := Option.some.inj h
          rw [eval_poly4_add, eval_poly4_scale, eval_substMonom? w hP hpm,
            eval_substVar? w hP htail]
          rfl
        · cases h

/-! ### Validation and boolean fact lemmas -/

/-- `isCanonicalOver` matches `CanonicalOver`. -/
theorem isCanonicalOver_iff [Fact p.Prime] {n : ℕ} {a : Coefficients p} :
    Opt.Poly4.isCanonicalOver n a = true ↔ CanonicalOver n a := by
  unfold Opt.Poly4.isCanonicalOver CanonicalOver
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hcan, hlt⟩
    refine ⟨sortedCoeffs_of_isCanonical hcan, fun t ht ↦ ?_⟩
    exact ⟨decide_eq_true_eq.mp (hlt t ht), ne_zero_of_isCanonical hcan t ht⟩
  · rintro ⟨hsort, hall⟩
    refine ⟨?_, fun t ht ↦ decide_eq_true_eq.mpr (hall t ht).1⟩
    induction a with
    | nil => simp [Opt.isCanonical]
    | cons t rest ih =>
      obtain ⟨i, c⟩ := t
      cases rest with
      | nil =>
        have hc : c ≠ 0 := (hall (i, c) List.mem_cons_self).2
        simp [Opt.isCanonical, ZMod.val_eq_zero, hc]
      | cons s rest' =>
        obtain ⟨j, d⟩ := s
        have hc : c ≠ 0 := (hall (i, c) List.mem_cons_self).2
        have hij : i < j := (List.pairwise_cons.mp hsort).1 (j, d) List.mem_cons_self
        have hrest := ih (List.pairwise_cons.mp hsort).2
          (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
        simp [Opt.isCanonical, ZMod.val_eq_zero, hc, hij, hrest]

/-- If `sub a b` is empty then `a` and `b` have the same value everywhere. -/
theorem eval_eq_of_sub_isEmpty [Fact p.Prime] {a b : Opt.Poly4 p}
    (h : (Opt.Poly4.sub a b).isEmpty = true) (w : ℕ → ZMod p) :
    Opt.Poly4.eval w a = Opt.Poly4.eval w b := by
  have he : Opt.Poly4.sub a b = [] := List.isEmpty_iff.mp h
  have hv : Opt.Poly4.eval w (Opt.Poly4.sub a b) = 0 := by rw [he]; rfl
  rw [eval_poly4_sub, sub_eq_zero] at hv
  exact hv

/-- Validating a row yields canonical sides and exact polynomial equality. -/
theorem validateRow_spec [Fact p.Prime] {n : ℕ} {f : Opt.Poly4 p} {q : NormalQuadratic p}
    (h : Opt.Poly4.validateRow n f q = true) :
    (CanonicalOver n q.A ∧ CanonicalOver n q.B ∧ CanonicalOver n q.C) ∧
      ∀ w, Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) = Opt.Poly4.eval w f := by
  unfold Opt.Poly4.validateRow at h
  simp only [Bool.and_eq_true] at h
  exact ⟨⟨isCanonicalOver_iff.mp h.1.1.1, isCanonicalOver_iff.mp h.1.1.2,
    isCanonicalOver_iff.mp h.1.2⟩, eval_eq_of_sub_isEmpty h.2⟩

/-- `toRow?` returns only validated rows matching `f`. -/
theorem toRow?_spec [Fact p.Prime] {n : ℕ} {f : Opt.Poly4 p} {q : NormalQuadratic p}
    (h : Opt.Poly4.toRow? n f = some q) :
    (CanonicalOver n q.A ∧ CanonicalOver n q.B ∧ CanonicalOver n q.C) ∧
      ∀ w, Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) = Opt.Poly4.eval w f := by
  unfold Opt.Poly4.toRow? at h
  split at h
  · split at h
    · rename_i hv
      obtain rfl := Option.some.inj h
      exact validateRow_spec hv
    · cases h
  · cases h

/-- A nonzero multiple of `b - b^2` vanishing forces `w b * w b = w b`. -/
theorem bitRow_bool [Fact p.Prime] {w : ℕ → ZMod p} {f : Opt.Poly4 p} {b : ℕ} {k : ZMod p}
    (hb : 0 < b) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k
      (Opt.Poly4.sub (Opt.Poly4.var b) (Opt.Poly4.mulRaw (Opt.Poly4.var b) (Opt.Poly4.var b))))).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w b * w b = w b := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hval := eval_eq_of_sub_isEmpty heq w
  rw [hf, eval_poly4_scale, eval_poly4_sub, eval_poly4_mulRaw, eval_poly4_var_pos w hb] at hval
  have hzero : w b - w b * w b = 0 := (mul_eq_zero.mp hval.symm).resolve_left hk0
  exact (sub_eq_zero.mp hzero).symm

/-- An `isZero` polynomial pair forces `w o * w o = w o`. -/
theorem isZeroPair_bool [Fact p.Prime] {w : ℕ → ZMod p} {f₁ f₂ A E : Opt.Poly4 p}
    {o : ℕ} {k₁ k₂ : ZMod p} (ho : 0 < o) (hk₁ : k₁.val != 0) (hk₂ : k₂.val != 0)
    (h₁ : (Opt.Poly4.sub f₁ (Opt.Poly4.add (Opt.Poly4.mulRaw A E)
      (Opt.Poly4.scale k₁ (Opt.Poly4.sub (Opt.Poly4.const 1) (Opt.Poly4.var o))))).isEmpty = true)
    (h₂ : (Opt.Poly4.sub f₂ (Opt.Poly4.scale k₂ (Opt.Poly4.mulRaw (Opt.Poly4.var o) E))).isEmpty = true)
    (hf₁ : Opt.Poly4.eval w f₁ = 0) (hf₂ : Opt.Poly4.eval w f₂ = 0) :
    w o * w o = w o := by
  have hk₁0 : k₁ ≠ 0 := fun h ↦ by simp [h] at hk₁
  have hk₂0 : k₂ ≠ 0 := fun h ↦ by simp [h] at hk₂
  have hv₁ := eval_eq_of_sub_isEmpty h₁ w
  have hv₂ := eval_eq_of_sub_isEmpty h₂ w
  rw [hf₁, eval_poly4_add, eval_poly4_mulRaw, eval_poly4_scale, eval_poly4_sub, eval_poly4_const,
    eval_poly4_var_pos w ho] at hv₁
  rw [hf₂, eval_poly4_scale, eval_poly4_mulRaw, eval_poly4_var_pos w ho] at hv₂
  have hprod : w o * Opt.Poly4.eval w E = 0 := (mul_eq_zero.mp hv₂.symm).resolve_left hk₂0
  rcases mul_eq_zero.mp hprod with h0 | hE
  · simp [h0]
  · rw [hE, mul_zero, zero_add] at hv₁
    have h1 : 1 - w o = 0 := (mul_eq_zero.mp hv₁.symm).resolve_left hk₁0
    have hwo : w o = 1 := (sub_eq_zero.mp h1).symm
    simp [hwo]

/-- A defining equation `k * (y - P) = 0` with `k ≠ 0` forces `w y = eval w P`. -/
theorem wireDef_eq [Fact p.Prime] {w : ℕ → ZMod p} {f P : Opt.Poly4 p} {y : ℕ} {k : ZMod p}
    (hy : 0 < y) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k (Opt.Poly4.sub (Opt.Poly4.var y) P))).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w y = Opt.Poly4.eval w P := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hv := eval_eq_of_sub_isEmpty heq w
  rw [hf, eval_poly4_scale, eval_poly4_sub, eval_poly4_var_pos w hy] at hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left hk0)

/-- A wire defined by a boolean-idempotent polynomial is boolean. -/
theorem derived_bool [Fact p.Prime] {w : ℕ → ZMod p} {isBool : ℕ → Bool}
    (hb : ∀ b, isBool b = true → w b * w b = w b)
    {f P : Opt.Poly4 p} {y : ℕ} {k : ZMod p} (hy : 0 < y) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k (Opt.Poly4.sub (Opt.Poly4.var y) P))).isEmpty = true)
    (hidem : (Opt.Poly4.reduceBool isBool (Opt.Poly4.sub (Opt.Poly4.mulRaw P P) P)).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w y * w y = w y := by
  have hwy := wireDef_eq hy hk heq hf
  have h0 : Opt.Poly4.eval w
      (Opt.Poly4.reduceBool isBool (Opt.Poly4.sub (Opt.Poly4.mulRaw P P) P)) = 0 := by
    rw [List.isEmpty_iff.mp hidem]; rfl
  rw [eval_reduceBool w isBool hb, eval_poly4_sub, eval_poly4_mulRaw, ← hwy, sub_eq_zero] at h0
  exact h0

/-- A wire defined by a polynomial idempotent under `reduceEnv` is boolean. -/
theorem derived_bool_env [Fact p.Prime] {w : ℕ → ZMod p} {isBool : ℕ → Bool}
    {isExcl : ℕ → ℕ → Bool}
    (hb : ∀ b, isBool b = true → w b * w b = w b)
    (he : ∀ u v, isExcl u v = true → w u * w v = 0)
    {f P : Opt.Poly4 p} {y : ℕ} {k : ZMod p} (hy : 0 < y) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k (Opt.Poly4.sub (Opt.Poly4.var y) P))).isEmpty = true)
    (hidem : (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.sub (Opt.Poly4.mulRaw P P) P)).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w y * w y = w y := by
  have hwy := wireDef_eq hy hk heq hf
  have h0 : Opt.Poly4.eval w
      (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.sub (Opt.Poly4.mulRaw P P) P)) = 0 := by
    rw [List.isEmpty_iff.mp hidem]; rfl
  rw [eval_poly4_reduceEnv w isBool isExcl hb he, eval_poly4_sub, eval_poly4_mulRaw, ← hwy,
    sub_eq_zero] at h0
  exact h0

/-- A nonzero multiple of `u * v` vanishing forces `w u * w v = 0`. -/
theorem zeroProd_excl [Fact p.Prime] {w : ℕ → ZMod p} {f : Opt.Poly4 p} {u v : ℕ} {k : ZMod p}
    (hu : 0 < u) (hv : 0 < v) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k
      (Opt.Poly4.mulRaw (Opt.Poly4.var u) (Opt.Poly4.var v)))).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w u * w v = 0 := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hval := eval_eq_of_sub_isEmpty heq w
  rw [hf, eval_poly4_scale, eval_poly4_mulRaw, eval_poly4_var_pos w hu,
    eval_poly4_var_pos w hv] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hk0

/-- A nonzero multiple of `o * (E + δ)` vanishing forces `w o * (eval w E + δ) = 0`. -/
theorem offsetFactor_zero [Fact p.Prime] {w : ℕ → ZMod p} {f E : Opt.Poly4 p} {o : ℕ}
    {δ k : ZMod p} (ho : 0 < o) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k
      (Opt.Poly4.mulRaw (Opt.Poly4.var o) (Opt.Poly4.add E (Opt.Poly4.const δ))))).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w o * (Opt.Poly4.eval w E + δ) = 0 := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  have hval := eval_eq_of_sub_isEmpty heq w
  rw [hf, eval_poly4_scale, eval_poly4_mulRaw, eval_poly4_var_pos w ho, eval_poly4_add,
    eval_poly4_const] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hk0

/-- Two offset zero products sharing `valE` with distinct offsets force `w u * w v = 0`. -/
theorem offsetPair_excl [Fact p.Prime] {w : ℕ → ZMod p} {u v : ℕ} {valE δ₁ δ₂ : ZMod p}
    (h₁ : w u * (valE + δ₁) = 0) (h₂ : w v * (valE + δ₂) = 0)
    (hne : (δ₁.val != δ₂.val) = true) :
    w u * w v = 0 := by
  by_cases hu : w u = 0
  · simp [hu]
  · by_cases hv : w v = 0
    · simp [hv]
    · have he1 : valE + δ₁ = 0 := (mul_eq_zero.mp h₁).resolve_left hu
      have he2 : valE + δ₂ = 0 := (mul_eq_zero.mp h₂).resolve_left hv
      have hdeq : δ₁ = δ₂ := add_left_cancel (he1.trans he2.symm)
      simp [hdeq] at hne

/-- A wire defined by `P` whose product with `v` reduces to zero is exclusive with `v`. -/
theorem derived_excl [Fact p.Prime] {w : ℕ → ZMod p} {isBool : ℕ → Bool}
    {isExcl : ℕ → ℕ → Bool}
    (hb : ∀ b, isBool b = true → w b * w b = w b)
    (he : ∀ u v, isExcl u v = true → w u * w v = 0)
    {f P : Opt.Poly4 p} {y v : ℕ} {k : ZMod p} (hy : 0 < y) (hv : 0 < v) (hk : k.val != 0)
    (heq : (Opt.Poly4.sub f (Opt.Poly4.scale k (Opt.Poly4.sub (Opt.Poly4.var y) P))).isEmpty = true)
    (hzero : (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.mulRaw P (Opt.Poly4.var v))).isEmpty = true)
    (hf : Opt.Poly4.eval w f = 0) :
    w y * w v = 0 := by
  have hwy := wireDef_eq hy hk heq hf
  have h0 : Opt.Poly4.eval w
      (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.mulRaw P (Opt.Poly4.var v))) = 0 := by
    rw [List.isEmpty_iff.mp hzero]; rfl
  rw [eval_poly4_reduceEnv w isBool isExcl hb he, eval_poly4_mulRaw, eval_poly4_var_pos w hv,
    ← hwy] at h0
  exact h0

end Clap.SoundComplete
