import Clap.Compiler.Opt.Poly

/-! Values, order and wires of the forms that the rows passes build. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### The value of terms -/

/-- The sum of each coefficient of `a` times `f` at its wire or monomial. -/
def termsValue {κ : Type} (f : κ → ZMod p) (a : List (κ × ZMod p)) : ZMod p :=
  (a.map fun t ↦ t.2 * f t.1).sum

/-- The value of `t :: a` is the value of `t` plus the value of `a`. -/
theorem termsValue_cons {κ : Type} (f : κ → ZMod p) (t : κ × ZMod p) (a : List (κ × ZMod p)) :
    termsValue f (t :: a) = t.2 * f t.1 + termsValue f a := by
  simp only [termsValue, List.map_cons, List.sum_cons]

/-- The value of `a ++ b` is the value of `a` plus the value of `b`. -/
theorem termsValue_append {κ : Type} (f : κ → ZMod p) (a b : List (κ × ZMod p)) :
    termsValue f (a ++ b) = termsValue f a + termsValue f b := by
  simp only [termsValue, List.map_append, List.sum_append]

/-- Terms in another order have the same value. -/
theorem termsValue_perm {κ : Type} (f : κ → ZMod p) {a b : List (κ × ZMod p)} (h : a.Perm b) :
    termsValue f a = termsValue f b :=
  (h.map _).sum_eq

/-- Dropping the zero terms keeps the value. -/
theorem termsValue_filter_ne_zero {κ : Type} (f : κ → ZMod p) :
    ∀ a : List (κ × ZMod p), termsValue f (a.filter (·.2.val != 0)) = termsValue f a
  | [] => rfl
  | t :: a => by
    by_cases h : t.2.val = 0
    · rw [List.filter_cons_of_neg (by simp only [h, bne_self_eq_false, Bool.false_eq_true,
          not_false_eq_true]), termsValue_filter_ne_zero f a, termsValue_cons,
        (ZMod.val_eq_zero t.2).mp h, zero_mul, zero_add]
    · rw [List.filter_cons_of_pos (by simp only [bne_iff_ne, ne_eq, h, not_false_eq_true]),
        termsValue_cons, termsValue_cons, termsValue_filter_ne_zero f a]

/-- A map that multiplies each coefficient by `k` multiplies the value by `k`. -/
theorem termsValue_map_mul {κ : Type} (f : κ → ZMod p) (k : ZMod p)
    (g : κ × ZMod p → κ × ZMod p) (hg : ∀ m d, g (m, d) = (m, k * d)) :
    ∀ a : List (κ × ZMod p), termsValue f (a.map g) = k * termsValue f a
  | [] => by simp only [termsValue, List.map_nil, List.sum_nil, mul_zero]
  | (m, d) :: a => by
    rw [List.map_cons, hg, termsValue_cons, termsValue_cons, termsValue_map_mul f k g hg a]
    ring

/-- `evalCoeffs` is `termsValue` over the wire values. -/
theorem evalCoeffs_eq_termsValue [Fact p.Prime] (w : ℕ → ZMod p) :
    ∀ a : Coefficients p, evalCoeffs w a = termsValue w a
  | [] => rfl
  | (i, v) :: a => by rw [evalCoeffs, evalCoeffs_eq_termsValue w a, termsValue_cons]

/-- When `g (i, c)` is worth `c * G i` for each term, `a.flatMap g` is worth `a` under `G`. -/
theorem termsValue_flatMap (f : ℕ → ZMod p) (g : ℕ × ZMod p → Coefficients p) (G : ℕ → ZMod p)
    (hg : ∀ i c, termsValue f (g (i, c)) = c * G i) :
    ∀ a : Coefficients p, termsValue f (a.flatMap g) = termsValue G a
  | [] => rfl
  | (i, c) :: a => by
    rw [List.flatMap_cons, termsValue_append, termsValue_cons, hg, termsValue_flatMap f g G hg a]

/-! ### Values under one changed wire -/

/-- The value of `a` reads `f` only at the wires of `a`. -/
theorem termsValue_congr {f g : ℕ → ZMod p} {a : Coefficients p} (h : ∀ t ∈ a, f t.1 = g t.1) :
    termsValue f a = termsValue g a := by
  unfold termsValue
  rw [List.map_congr_left fun t ht ↦ by rw [h t ht]]

/-- The value of `a` reads `w` only at the wires of `a`. -/
theorem evalCoeffs_congr [Fact p.Prime] {w w' : ℕ → ZMod p} {a : Coefficients p}
    (h : ∀ t ∈ a, w t.1 = w' t.1) : evalCoeffs w a = evalCoeffs w' a := by
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, termsValue_congr h]

/-- Changing a wire that is not in `a` keeps the value of `a`. -/
theorem termsValue_update_of_not_mem (f : ℕ → ZMod p) {v : ℕ} (x : ZMod p) {a : Coefficients p}
    (h : ∀ t ∈ a, t.1 ≠ v) : termsValue (Function.update f v x) a = termsValue f a :=
  termsValue_congr fun t ht ↦ Function.update_of_ne (h t ht) x f

/-- Sorted terms with the term `(v, c)` are worth `c * f v` plus the other terms. -/
theorem termsValue_eq_mul_add_filter {f : ℕ → ZMod p} {v : ℕ} {c : ZMod p} :
    ∀ {a : Coefficients p}, a.Pairwise (fun s t ↦ s.1 < t.1) → (v, c) ∈ a →
      termsValue f a = c * f v + termsValue f (a.filter (·.1 != v))
  | [], _, h => absurd h List.not_mem_nil
  | (i, d) :: a, hs, h => by
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hkeep : a.filter (·.1 != v) = a := List.filter_eq_self.mpr fun t ht ↦ by
        have := hs.1 t ht
        simp only [bne_iff_ne, ne_eq]
        omega
      rw [List.filter_cons_of_neg (by simp only [bne_self_eq_false, Bool.false_eq_true,
        not_false_eq_true]), hkeep, termsValue_cons]
    · have hne : i ≠ v := by
        have := hs.1 (v, c) h
        omega
      rw [List.filter_cons_of_pos (by simpa only [bne_iff_ne, ne_eq] using hne), termsValue_cons,
        termsValue_cons, termsValue_eq_mul_add_filter hs.2 h]
      ring

/-- In sorted terms with the term `(v, c)`, moving `v` from 0 to `x` adds `c * x` to the value. -/
theorem termsValue_update (f : ℕ → ZMod p) {v : ℕ} (x : ZMod p) {c : ZMod p} :
    ∀ {a : Coefficients p}, a.Pairwise (fun s t ↦ s.1 < t.1) → (v, c) ∈ a →
      termsValue (Function.update f v x) a = termsValue (Function.update f v 0) a + c * x := by
  intro a hs h
  have hne : ∀ t ∈ a.filter (·.1 != v), t.1 ≠ v := fun t ht ↦ by
    simpa only [bne_iff_ne, ne_eq] using (List.mem_filter.mp ht).2
  rw [termsValue_eq_mul_add_filter hs h, termsValue_eq_mul_add_filter hs h,
    termsValue_update_of_not_mem f x hne, termsValue_update_of_not_mem f 0 hne,
    Function.update_self, Function.update_self]
  ring

/-! ### Canonical and monic forms -/

/-- A fold whose step adds the value of each term adds the value of the whole list. -/
theorem termsValue_foldl_sum {κ : Type} (f : κ → ZMod p)
    (g : List (κ × ZMod p) → κ × ZMod p → List (κ × ZMod p))
    (hg : ∀ acc t, termsValue f (g acc t) = termsValue f acc + t.2 * f t.1) :
    ∀ a acc : List (κ × ZMod p), termsValue f (a.foldl g acc) = termsValue f acc + termsValue f a
  | [], acc => by simp only [termsValue, List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | t :: a, acc => by
    rw [List.foldl_cons, termsValue_foldl_sum f g hg a, hg, termsValue_cons]
    ring

/-- `sumSorted` keeps the value. -/
theorem termsValue_sumSorted [Fact p.Prime] {κ : Type} [BEq κ] [LawfulBEq κ] (f : κ → ZMod p)
    (a : List (κ × ZMod p)) : termsValue f (Opt.sumSorted a) = termsValue f a := by
  unfold Opt.sumSorted
  dsimp only
  rw [termsValue_perm f (List.reverse_perm _), termsValue_filter_ne_zero,
    termsValue_foldl_sum f _ ?hg]
  · simp only [termsValue, List.map_nil, List.sum_nil, zero_add]
  case hg =>
    intro acc t
    obtain ⟨i, c⟩ := t
    dsimp only
    split
    · rename_i j d rest
      split
      · rename_i h
        rw [eq_of_beq h]
        simp only [termsValue_cons]
        ring
      · rw [termsValue_cons]
        ring
    · simp only [termsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        zero_add]

/-- `sumSorted` leaves no zero coefficient. -/
theorem ne_zero_of_mem_sumSorted [Fact p.Prime] {κ : Type} [BEq κ] {a : List (κ × ZMod p)} :
    ∀ t ∈ Opt.sumSorted a, t.2 ≠ 0 := by
  intro t ht
  unfold Opt.sumSorted at ht
  simp only [List.mem_reverse, List.mem_filter, bne_iff_ne, ne_eq] at ht
  intro h
  exact ht.2 (by rw [h, ZMod.val_zero])

/-- A form that `isCanonical` accepts has no zero coefficient. -/
theorem ne_zero_of_isCanonical :
    ∀ {a : Coefficients p}, Opt.isCanonical a = true → ∀ t ∈ a, t.2 ≠ 0
  | [], _, t, ht => absurd ht List.not_mem_nil
  | [(i, c)], h, t, ht => by
    rw [List.mem_singleton] at ht
    subst ht
    simp only [Opt.isCanonical, bne_iff_ne, ne_eq] at h
    exact fun hc ↦ h (by rw [show c = 0 from hc, ZMod.val_zero])
  | (i, c) :: (j, d) :: rest, h, t, ht => by
    simp only [Opt.isCanonical, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact fun hc ↦ h.1.1 (by rw [show c = 0 from hc, ZMod.val_zero])
    · exact ne_zero_of_isCanonical h.2 t ht

/-- `canonical` keeps the value. -/
theorem termsValue_canonical [Fact p.Prime] (f : ℕ → ZMod p) (a : Coefficients p) :
    termsValue f (Opt.canonical a) = termsValue f a := by
  unfold Opt.canonical
  split
  · rfl
  · rw [termsValue_sumSorted, termsValue_perm f (List.mergeSort_perm _ _)]

/-- `canonical` leaves no zero coefficient. -/
theorem ne_zero_of_mem_canonical [Fact p.Prime] {a : Coefficients p} :
    ∀ t ∈ Opt.canonical a, t.2 ≠ 0 := by
  unfold Opt.canonical
  split
  · rename_i h
    exact ne_zero_of_isCanonical h
  · exact ne_zero_of_mem_sumSorted

/-- `scaled k` multiplies the value by `k`. -/
theorem termsValue_scaled [Fact p.Prime] (f : ℕ → ZMod p) (k : ZMod p) (a : Coefficients p) :
    termsValue f (Opt.scaled k a) = k * termsValue f a := by
  unfold Opt.scaled
  dsimp only
  rw [termsValue_filter_ne_zero, termsValue_map_mul f k _ ?hg]
  case hg => intro m d; rfl

/-- `negated` negates the value. -/
theorem termsValue_negated [Fact p.Prime] (f : ℕ → ZMod p) (a : Coefficients p) :
    termsValue f (Opt.negated a) = -termsValue f a := by
  unfold Opt.negated
  dsimp only
  rw [termsValue_filter_ne_zero, termsValue_map_mul f (-1) _ ?hg, neg_one_mul]
  case hg => intro m d; simp only [neg_mul, one_mul]

/-- `inv c` is nonzero when `c` is. -/
theorem inv_ne_zero_of_ne_zero [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) : Opt.inv c ≠ 0 := by
  unfold Opt.inv
  split
  · exact hc
  · exact inv_ne_zero hc

/-- `inv c * c` is 1 when `c` is nonzero. -/
theorem inv_mul_self_of_ne_zero [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) : Opt.inv c * c = 1 := by
  unfold Opt.inv
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have h1 : c = 1 := ZMod.val_injective p (by rw [ZMod.val_one]; exact beq_iff_eq.mp h)
      rw [h1, one_mul]
    · have h1 : c + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val c, ← Nat.cast_one, ← Nat.cast_add, beq_iff_eq.mp h,
          ZMod.natCast_self]
      rw [eq_neg_of_add_eq_zero_left h1, neg_mul_neg, one_mul]
  · exact inv_mul_cancel₀ hc

/-- `monic` multiplies the value by the scale it returns. -/
theorem termsValue_monic [Fact p.Prime] {κ : Type} (f : κ → ZMod p) (a : List (κ × ZMod p)) :
    termsValue f (Opt.monic a).1 = (Opt.monic a).2 * termsValue f a := by
  unfold Opt.monic
  split
  · simp only [termsValue, List.map_nil, List.sum_nil, mul_zero]
  · dsimp only
    split
    · rename_i h
      have h1 : Opt.inv _ = (1 : ZMod p) :=
        ZMod.val_injective p (by rw [ZMod.val_one]; exact beq_iff_eq.mp h)
      rw [h1, one_mul]
    · rw [termsValue_map_mul f _ _ ?hg]
      case hg => intro m d; rfl

/-- The scale of `monic` is nonzero when no coefficient is zero. -/
theorem monic_snd_ne_zero [Fact p.Prime] {κ : Type} {a : List (κ × ZMod p)}
    (h : ∀ t ∈ a, t.2 ≠ 0) : (Opt.monic a).2 ≠ 0 := by
  unfold Opt.monic
  split
  · exact one_ne_zero
  · dsimp only
    split
    · exact inv_ne_zero_of_ne_zero (h _ List.mem_cons_self)
    · exact inv_ne_zero_of_ne_zero (h _ List.mem_cons_self)

/-! ### Canonical forms are sorted -/

/-- A form that `isCanonical` accepts has strictly increasing wires. -/
theorem sortedCoeffs_of_isCanonical :
    ∀ {a : Coefficients p}, Opt.isCanonical a = true → SortedCoeffs a
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | (i, c) :: (j, d) :: rest, h => by
    simp only [Opt.isCanonical, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    have ih := sortedCoeffs_of_isCanonical h.2
    unfold SortedCoeffs at ih ⊢
    rw [List.pairwise_cons]
    refine ⟨fun t ht ↦ ?_, ih⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1.2
    · exact lt_trans h.1.2 (List.rel_of_pairwise_cons ih ht)

/-- Folding sorted terms with the step of `sumSorted` keeps the wires strictly decreasing. -/
theorem pairwise_foldl_merge (g : Coefficients p → ℕ × ZMod p → Coefficients p)
    (hnil : ∀ t, g [] t = [t])
    (hcons : ∀ j d rest t, g ((j, d) :: rest) t =
      if (t.1 == j) = true then (j, d + t.2) :: rest else t :: (j, d) :: rest) :
    ∀ (a acc : Coefficients p), a.Pairwise (fun s t ↦ s.1 ≤ t.1) →
      acc.Pairwise (fun s t ↦ t.1 < s.1) → (∀ s ∈ acc.head?, ∀ t ∈ a, s.1 ≤ t.1) →
      (a.foldl g acc).Pairwise (fun s t ↦ t.1 < s.1)
  | [], _, _, hacc, _ => hacc
  | t :: a, acc, ha, hacc, hhead => by
    rw [List.pairwise_cons] at ha
    rw [List.foldl_cons]
    apply pairwise_foldl_merge g hnil hcons a _ ha.2
    · rcases acc with _ | ⟨⟨j, d⟩, rest⟩
      · rw [hnil]
        exact List.pairwise_singleton _ _
      · rw [hcons]
        have hjt : j ≤ t.1 := hhead (j, d) rfl t (List.mem_cons_self ..)
        split
        · rename_i h
          rw [List.pairwise_cons] at hacc ⊢
          exact ⟨fun s hs ↦ hacc.1 s hs, hacc.2⟩
        · rename_i h
          have hlt : j < t.1 := lt_of_le_of_ne hjt fun e ↦ h (by rw [e, beq_self_eq_true])
          rw [List.pairwise_cons]
          refine ⟨fun s hs ↦ ?_, hacc⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact hlt
          · exact lt_trans (List.rel_of_pairwise_cons hacc hs) hlt
    · intro s hs u hu
      rcases acc with _ | ⟨⟨j, d⟩, rest⟩
      · rw [hnil] at hs
        obtain rfl := Option.some.inj hs
        exact ha.1 u hu
      · rw [hcons] at hs
        split at hs
        · rename_i h
          obtain rfl := Option.some.inj hs
          rw [beq_iff_eq] at h
          exact h ▸ ha.1 u hu
        · obtain rfl := Option.some.inj hs
          exact ha.1 u hu

/-- `sumSorted` of terms sorted by wire has strictly increasing wires. -/
theorem sortedCoeffs_sumSorted [Fact p.Prime] {a : Coefficients p}
    (h : a.Pairwise (fun s t ↦ s.1 ≤ t.1)) : SortedCoeffs (Opt.sumSorted a) := by
  unfold Opt.sumSorted SortedCoeffs
  dsimp only
  rw [List.pairwise_reverse]
  exact (pairwise_foldl_merge _ (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl) a [] h List.Pairwise.nil
    (by simp only [List.head?_nil, Option.mem_def, reduceCtorEq, Prod.forall, IsEmpty.forall_iff,
      implies_true])).filter _

/-- `canonical` gives strictly increasing wires. -/
theorem sortedCoeffs_canonical [Fact p.Prime] (a : Coefficients p) :
    SortedCoeffs (Opt.canonical a) := by
  unfold Opt.canonical
  split
  · exact sortedCoeffs_of_isCanonical ‹_›
  · apply sortedCoeffs_sumSorted
    exact (List.pairwise_mergeSort
      (fun _ _ _ h₁ h₂ ↦ by simp_all only [Bool.not_eq_true, decide_eq_true_eq]; omega)
      (fun _ _ ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) a).imp
      fun h ↦ by simpa only [decide_eq_true_eq] using h

/-! ### Linear forms and polynomials -/

/-- A form that `constantOf?` reads as `k` is worth `k` times the value of ONE. -/
theorem termsValue_of_constantOf? [Fact p.Prime] (w : ℕ → ZMod p) {a : Coefficients p}
    {k : ZMod p} (h : Opt.constantOf? a = some k) : termsValue w a = k * w 0 := by
  unfold Opt.constantOf? at h
  split at h
  · cases h
    simp only [termsValue, List.map_nil, List.sum_nil, zero_mul]
  · cases h
    simp only [termsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · cases h

/-- A form that `isZeroForm` accepts is worth 0. -/
theorem termsValue_of_isZeroForm (w : ℕ → ZMod p) {a : Coefficients p}
    (h : Opt.isZeroForm a = true) : termsValue w a = 0 := by
  unfold Opt.isZeroForm at h
  split at h
  · rfl
  · rename_i k
    rw [(ZMod.val_eq_zero k).mp (beq_iff_eq.mp h)]
    simp only [termsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul,
      add_zero]
  · cases h

/-- When ONE is 1 the linear form of `x * y` is worth the product of their values. -/
theorem termsValue_mulLinear? [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    {x y L : Coefficients p} (h : Opt.mulLinear? x y = some L) :
    termsValue w L = termsValue w x * termsValue w y := by
  unfold Opt.mulLinear? at h
  split at h
  · rename_i k hk
    cases h
    rw [termsValue_scaled, termsValue_of_constantOf? w hk, h0, mul_one]
  · rename_i k _ hk
    cases h
    rw [termsValue_scaled, termsValue_of_constantOf? w hk, h0, mul_one, mul_comm]
  · cases h

/-- When ONE is 1 the linear form of a row is worth `A * B - C`. -/
theorem termsValue_linearForm? [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    {A B C L : Coefficients p} (h : Opt.linearForm? A B C = some L) :
    termsValue w L = termsValue w A * termsValue w B - termsValue w C := by
  unfold Opt.linearForm? at h
  obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [termsValue_append, termsValue_mulLinear? h0 hM, termsValue_negated, sub_eq_add_neg]

/-- `Poly.canonical` keeps the value. -/
theorem termsValue_poly_canonical [Fact p.Prime] (f : ℕ × ℕ → ZMod p) (a : Opt.Poly p) :
    termsValue f (Opt.Poly.canonical a) = termsValue f a := by
  unfold Opt.Poly.canonical
  rw [termsValue_sumSorted, termsValue_perm f (List.mergeSort_perm _ _)]

/-- `Poly.add` adds the values. -/
theorem termsValue_poly_add [Fact p.Prime] (f : ℕ × ℕ → ZMod p) (a b : Opt.Poly p) :
    termsValue f (Opt.Poly.add a b) = termsValue f a + termsValue f b := by
  unfold Opt.Poly.add
  rw [termsValue_sumSorted, termsValue_perm f (List.merge_perm_append _), termsValue_append]

/-- `Poly.sub` subtracts the values. -/
theorem termsValue_poly_sub [Fact p.Prime] (f : ℕ × ℕ → ZMod p) (a b : Opt.Poly p) :
    termsValue f (Opt.Poly.sub a b) = termsValue f a - termsValue f b := by
  unfold Opt.Poly.sub
  dsimp only
  rw [termsValue_poly_add, termsValue_map_mul f (-1) _ ?hg, neg_one_mul, sub_eq_add_neg]
  case hg => intro m d; simp only [neg_mul, one_mul]

/-- `Poly.scale k` multiplies the value by `k`. -/
theorem termsValue_poly_scale [Fact p.Prime] (f : ℕ × ℕ → ZMod p) (k : ZMod p) (a : Opt.Poly p) :
    termsValue f (Opt.Poly.scale k a) = k * termsValue f a := by
  unfold Opt.Poly.scale
  split
  · rename_i h
    rw [(ZMod.val_eq_zero k).mp (beq_iff_eq.mp h), zero_mul]
    rfl
  · exact termsValue_map_mul f k _ (fun _ _ ↦ rfl) a

/-- `Poly.sub` leaves no zero coefficient. -/
theorem ne_zero_of_mem_poly_sub [Fact p.Prime] {a b : Opt.Poly p} :
    ∀ t ∈ Opt.Poly.sub a b, t.2 ≠ 0 := by
  unfold Opt.Poly.sub Opt.Poly.add
  exact ne_zero_of_mem_sumSorted

/-- When ONE is 1 a form keeps its value as a polynomial. -/
theorem termsValue_ofCoeffs {w : ℕ → ZMod p} (h0 : w 0 = 1) :
    ∀ a : Coefficients p,
      termsValue (fun m ↦ w m.1 * w m.2) (Opt.Poly.ofCoeffs a) = termsValue w a
  | [] => rfl
  | (i, c) :: a => by
    have ih := termsValue_ofCoeffs h0 a
    unfold Opt.Poly.ofCoeffs at ih ⊢
    rw [List.map_cons, termsValue_cons, termsValue_cons, ih]
    simp only [h0, one_mul]

/-- `Poly.mul` of two forms is worth the product of their values. -/
theorem termsValue_poly_mul [Fact p.Prime] (w : ℕ → ZMod p) (a b : Coefficients p) :
    termsValue (fun m ↦ w m.1 * w m.2) (Opt.Poly.mul a b) = termsValue w a * termsValue w b := by
  unfold Opt.Poly.mul
  dsimp only
  rw [termsValue_poly_canonical]
  induction a with
  | nil => simp only [termsValue, List.flatMap_nil, List.map_nil, List.sum_nil, zero_mul]
  | cons t a ih =>
    obtain ⟨i, c⟩ := t
    rw [List.flatMap_cons, termsValue_append, ih, termsValue_cons]
    dsimp only
    rw [add_mul]
    congr 1
    clear ih
    induction b with
    | nil => simp only [termsValue, List.map_nil, List.sum_nil, mul_zero]
    | cons s b ihb =>
      obtain ⟨j, d⟩ := s
      rw [List.map_cons, termsValue_cons, termsValue_cons, ihb]
      dsimp only
      rcases le_total i j with hij | hij
      · rw [min_eq_left hij, max_eq_right hij]
        ring
      · rw [min_eq_right hij, max_eq_left hij]
        ring

/-! ### The wires of a form -/

/-- Each wire of `canonical a` is a wire of `a`. -/
theorem fst_mem_of_mem_canonical [Fact p.Prime] {a : Coefficients p} {t : ℕ × ZMod p}
    (ht : t ∈ Opt.canonical a) : ∃ s ∈ a, s.1 = t.1 := by
  by_contra hn
  have hne : ∀ s ∈ a, s.1 ≠ t.1 := fun s hs e ↦ hn ⟨s, hs, e⟩
  have h1 := termsValue_update (fun _ ↦ (0 : ZMod p)) (1 : ZMod p) (v := t.1) (c := t.2)
    (sortedCoeffs_canonical a) ht
  rw [termsValue_canonical, termsValue_canonical, termsValue_update_of_not_mem _ _ hne,
    termsValue_update_of_not_mem _ _ hne, mul_one] at h1
  exact ne_zero_of_mem_canonical t ht (by simpa only [left_eq_add] using h1)

/-- When `a` is over wires below `N`, so is `scaled k a`. -/
theorem lt_of_mem_scaled [Fact p.Prime] {N : ℕ} {k : ZMod p} {a : Coefficients p}
    (ha : ∀ t ∈ a, t.1 < N) : ∀ t ∈ Opt.scaled k a, t.1 < N := by
  intro t ht
  unfold Opt.scaled at ht
  dsimp only at ht
  obtain ⟨⟨i, c⟩, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
  exact ha (i, c) hs

/-- When `A`, `B` and `C` are over wires below `N`, so is their linear form. -/
theorem lt_of_mem_linearForm? [Fact p.Prime] {N : ℕ} {A B C L : Coefficients p}
    (hA : ∀ t ∈ A, t.1 < N) (hB : ∀ t ∈ B, t.1 < N) (hC : ∀ t ∈ C, t.1 < N)
    (h : Opt.linearForm? A B C = some L) : ∀ t ∈ L, t.1 < N := by
  unfold Opt.linearForm? at h
  obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · unfold Opt.mulLinear? at hM
    split at hM
    · obtain rfl := Option.some.inj hM
      exact lt_of_mem_scaled hB t ht
    · obtain rfl := Option.some.inj hM
      exact lt_of_mem_scaled hA t ht
    · cases hM
  · unfold Opt.negated at ht
    dsimp only at ht
    obtain ⟨⟨i, c⟩, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact hC (i, c) hs

/-! ### Keys and homogeneous quadratic decomposition -/

deriving instance ReflBEq, LawfulBEq for Opt.QuadKey

/-- `L` with each number read as a coefficient in `ZMod p`. -/
def unkey (L : List (ℕ × ℕ)) : Coefficients p := L.map fun t ↦ (t.1, (t.2 : ZMod p))

/-- `unkey` undoes `key`. -/
theorem unkey_key [Fact p.Prime] : ∀ a : Coefficients p, unkey (Opt.key a) = a
  | [] => rfl
  | (i, c) :: a => by
    have ih := unkey_key a
    unfold Opt.key unkey at ih ⊢
    simp only [List.map_cons, ih, ZMod.natCast_zmod_val]

/-- Every term of the tail of `splitConst a` is a term of `a`. -/
theorem mem_splitConst_snd [Fact p.Prime] {a : Coefficients p} {t : ℕ × ZMod p}
    (ht : t ∈ (Opt.splitConst a).2) : t ∈ a := by
  unfold Opt.splitConst at ht
  split at ht
  · exact List.mem_cons_of_mem _ ht
  · exact ht

/-- When ONE is 1, `a` is worth its wire-0 constant plus its remaining terms. -/
theorem termsValue_splitConst [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1) (a : Coefficients p) :
    termsValue w a = (Opt.splitConst a).1 + termsValue w (Opt.splitConst a).2 := by
  unfold Opt.splitConst
  split
  · simp only [termsValue_cons, h0, mul_one]
  · simp only [zero_add]

/-- When ONE is 1, `quadRHS` is worth `C - a₀ * Bh - b₀ * Ah - a₀ * b₀`. -/
theorem termsValue_quadRHS [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1) (a₀ : ZMod p)
    (Ah : Coefficients p) (b₀ : ZMod p) (Bh C : Coefficients p) :
    termsValue w (Opt.quadRHS a₀ Ah b₀ Bh C) =
      termsValue w C - a₀ * termsValue w Bh - b₀ * termsValue w Ah - a₀ * b₀ := by
  unfold Opt.quadRHS
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [(ZMod.val_eq_zero a₀).mp h.1, (ZMod.val_eq_zero b₀).mp h.2, termsValue_canonical]
    ring
  · dsimp only
    rw [termsValue_canonical, termsValue_append, termsValue_append, termsValue_append]
    have htA : termsValue w (if (b₀.val == 0) = true then [] else Opt.scaled (-b₀) Ah) =
        -b₀ * termsValue w Ah := by
      split
      · rename_i hb
        rw [(ZMod.val_eq_zero b₀).mp (beq_iff_eq.mp hb), neg_zero, zero_mul]
        rfl
      · rw [termsValue_scaled]
    have htB : termsValue w (if (a₀.val == 0) = true then [] else Opt.scaled (-a₀) Bh) =
        -a₀ * termsValue w Bh := by
      split
      · rename_i ha
        rw [(ZMod.val_eq_zero a₀).mp (beq_iff_eq.mp ha), neg_zero, zero_mul]
        rfl
      · rw [termsValue_scaled]
    have ht0 : termsValue w (if ((-(a₀ * b₀)).val == 0) = true then [] else [(0, -(a₀ * b₀))]) =
        -(a₀ * b₀) := by
      split
      · rename_i hc
        rw [(ZMod.val_eq_zero _).mp (beq_iff_eq.mp hc)]
        rfl
      · simp only [termsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
          mul_one, add_zero]
    rw [htA, htB, ht0]
    ring

/-- When ONE is 1, the homogeneous product equals `quadRHS` exactly when `A * B = C`. -/
theorem termsValue_mul_eq_iff_quadRHS [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (A B C : Coefficients p) :
    termsValue w (Opt.splitConst A).2 * termsValue w (Opt.splitConst B).2 =
      termsValue w (Opt.quadRHS (Opt.splitConst A).1 (Opt.splitConst A).2
        (Opt.splitConst B).1 (Opt.splitConst B).2 C) ↔
    termsValue w A * termsValue w B = termsValue w C := by
  rw [termsValue_quadRHS h0, termsValue_splitConst h0 A, termsValue_splitConst h0 B]
  have hid :
      termsValue w (Opt.splitConst A).2 * termsValue w (Opt.splitConst B).2 -
        (termsValue w C - (Opt.splitConst A).1 * termsValue w (Opt.splitConst B).2 -
          (Opt.splitConst B).1 * termsValue w (Opt.splitConst A).2 -
          (Opt.splitConst A).1 * (Opt.splitConst B).1) =
      ((Opt.splitConst A).1 + termsValue w (Opt.splitConst A).2) *
        ((Opt.splitConst B).1 + termsValue w (Opt.splitConst B).2) - termsValue w C := by
    ring
  rw [← sub_eq_zero, hid, sub_eq_zero]

/-- When `a` is over wires below `N`, so is `negated a`. -/
theorem lt_of_mem_negated [Fact p.Prime] {N : ℕ} {a : Coefficients p}
    (ha : ∀ t ∈ a, t.1 < N) : ∀ t ∈ Opt.negated a, t.1 < N := by
  intro t ht
  unfold Opt.negated at ht
  dsimp only at ht
  obtain ⟨⟨i, c⟩, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
  exact ha (i, c) hs

/-- When `Ah`, `Bh` and `C` are over wires below `N` and `0 < N`, so is `quadRHS`. -/
theorem lt_of_mem_quadRHS [Fact p.Prime] {N : ℕ} (h0 : 0 < N) {a₀ : ZMod p} {Ah : Coefficients p}
    {b₀ : ZMod p} {Bh C : Coefficients p} (hAh : ∀ t ∈ Ah, t.1 < N) (hBh : ∀ t ∈ Bh, t.1 < N)
    (hC : ∀ t ∈ C, t.1 < N) : ∀ t ∈ Opt.quadRHS a₀ Ah b₀ Bh C, t.1 < N := by
  intro t ht
  unfold Opt.quadRHS at ht
  split at ht
  · obtain ⟨s, hs, e⟩ := fst_mem_of_mem_canonical ht
    exact e ▸ hC s hs
  · dsimp only at ht
    obtain ⟨s, hs, e⟩ := fst_mem_of_mem_canonical ht
    rw [← e]
    rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs with hs | hs
        · split at hs
          · cases hs
          · rw [List.mem_singleton] at hs
            subst hs
            exact h0
        · exact hC s hs
      · split at hs
        · cases hs
        · exact lt_of_mem_scaled hBh s hs
    · split at hs
      · cases hs
      · exact lt_of_mem_scaled hAh s hs

/-- When `A`, `B` and `C` are over wires below `N` and `0 < N`, so is the form of `quadEntry?`. -/
theorem lt_of_mem_quadEntry? [Fact p.Prime] {N : ℕ} (h0 : 0 < N) {A B C : Coefficients p}
    (hA : ∀ t ∈ A, t.1 < N) (hB : ∀ t ∈ B, t.1 < N) (hC : ∀ t ∈ C, t.1 < N)
    {qk : Opt.QuadKey p} {Lm : Coefficients p} (h : Opt.quadEntry? A B C = some (qk, Lm)) :
    ∀ t ∈ Lm, t.1 < N := by
  have hL : ∀ t ∈ Opt.quadRHS (Opt.splitConst A).1 (Opt.splitConst A).2
      (Opt.splitConst B).1 (Opt.splitConst B).2 C, t.1 < N :=
    lt_of_mem_quadRHS h0 (fun t ht ↦ hA t (mem_splitConst_snd ht))
      (fun t ht ↦ hB t (mem_splitConst_snd ht)) hC
  have hsc : ∀ (u : ZMod p) (t : ℕ × ZMod p),
      t ∈ (if (u.val == 1) = true then Opt.quadRHS (Opt.splitConst A).1 (Opt.splitConst A).2
        (Opt.splitConst B).1 (Opt.splitConst B).2 C
      else Opt.scaled u (Opt.quadRHS (Opt.splitConst A).1 (Opt.splitConst A).2
        (Opt.splitConst B).1 (Opt.splitConst B).2 C)) → t.1 < N := by
    intro u t ht
    split at ht
    · exact hL t ht
    · exact lt_of_mem_scaled hL t ht
  unfold Opt.quadEntry? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hsc _
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hsc _

end Clap.SoundComplete
