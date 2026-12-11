import Clap.SoundComplete.Stages.Lowering

/-! The keys of the rows, the rows `duplicates` keeps, and the facts that make it a rows pass. -/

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

/-! ### Keys -/

deriving instance ReflBEq, LawfulBEq for Opt.Duplicates.Key

/-- `L` with each number read as a coefficient in `ZMod p`. -/
def unkey (L : List (ℕ × ℕ)) : Coefficients p := L.map fun t ↦ (t.1, (t.2 : ZMod p))

/-- `unkey` undoes `key`. -/
theorem unkey_key [Fact p.Prime] : ∀ a : Coefficients p, unkey (Opt.key a) = a
  | [] => rfl
  | (i, c) :: a => by
    have ih := unkey_key a
    unfold Opt.key unkey at ih ⊢
    simp only [List.map_cons, ih, ZMod.natCast_zmod_val]

/-- The equation of a key holds under `w`. -/
def _root_.Clap.Opt.Duplicates.Key.Holds :
    Opt.Duplicates.Key p → (ℕ → ZMod p) → Prop
  | .lin L, w => termsValue w (unkey (p := p) L) = 0
  | .poly f, w => termsValue (fun m ↦ w m.1 * w m.2) f = 0
  | .quad A B C, w => termsValue w (unkey (p := p) A) * termsValue w (unkey B) =
      termsValue w (unkey C)

/-- A key that is `0 = 0` holds under every `w`. -/
theorem _root_.Clap.Opt.Duplicates.Key.holds_of_trivial {w : ℕ → ZMod p} :
    ∀ {k : Opt.Duplicates.Key p}, k.trivial = true → k.Holds w
  | .lin L, h => by
    simp only [Opt.Duplicates.Key.trivial, List.isEmpty_iff] at h
    subst h
    rfl
  | .poly f, h => by
    simp only [Opt.Duplicates.Key.trivial, List.isEmpty_iff] at h
    subst h
    rfl
  | .quad .., h => by simp only [Opt.Duplicates.Key.trivial, Bool.false_eq_true] at h

/-- When ONE is 1 the key of a row holds exactly when the row does. -/
theorem _root_.Clap.Opt.Duplicates.holds_keyOf [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (q : NormalQuadratic p) : (Opt.Duplicates.keyOf q).Holds w ↔ q.Holds w := by
  unfold Opt.Duplicates.keyOf NormalQuadratic.Holds
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
    ← termsValue_canonical w q.A, ← termsValue_canonical w q.B, ← termsValue_canonical w q.C]
  dsimp only
  split
  · rename_i L hL
    simp only [Opt.Duplicates.Key.Holds, unkey_key, termsValue_monic]
    rw [mul_eq_zero_iff_left (monic_snd_ne_zero ne_zero_of_mem_canonical),
      termsValue_canonical w L, termsValue_linearForm? h0 hL, sub_eq_zero]
  · split
    · simp only [Opt.Duplicates.Key.Holds, termsValue_monic]
      rw [mul_eq_zero_iff_left (monic_snd_ne_zero ne_zero_of_mem_poly_sub), termsValue_poly_sub,
        termsValue_poly_mul, termsValue_ofCoeffs h0, sub_eq_zero]
    · rcases hA : Opt.monic (Opt.canonical q.A) with ⟨A', u⟩
      rcases hB : Opt.monic (Opt.canonical q.B) with ⟨B', v⟩
      dsimp only
      have hu : u ≠ 0 := by
        have := monic_snd_ne_zero (ne_zero_of_mem_canonical (a := q.A))
        rw [hA] at this
        exact this
      have hv : v ≠ 0 := by
        have := monic_snd_ne_zero (ne_zero_of_mem_canonical (a := q.B))
        rw [hB] at this
        exact this
      have hA' : termsValue w A' = u * termsValue w (Opt.canonical q.A) := by
        have := termsValue_monic w (Opt.canonical q.A)
        rw [hA] at this
        exact this
      have hB' : termsValue w B' = v * termsValue w (Opt.canonical q.B) := by
        have := termsValue_monic w (Opt.canonical q.B)
        rw [hB] at this
        exact this
      have hC' : termsValue w (if (u * v).val == 1 then Opt.canonical q.C
          else Opt.scaled (u * v) (Opt.canonical q.C)) =
          (u * v) * termsValue w (Opt.canonical q.C) := by
        split
        · rename_i h
          have h1 : u * v = 1 :=
            ZMod.val_injective p (by rw [ZMod.val_one]; exact beq_iff_eq.mp h)
          rw [h1, one_mul]
        · rw [termsValue_scaled]
      have key : termsValue w A' * termsValue w B' = (u * v) *
          (termsValue w (Opt.canonical q.A) * termsValue w (Opt.canonical q.B)) := by
        rw [hA', hB']
        ring
      split
      · simp only [Opt.Duplicates.Key.Holds, unkey_key]
        rw [hC', mul_comm (termsValue w B'), key, mul_right_inj' (mul_ne_zero hu hv)]
      · simp only [Opt.Duplicates.Key.Holds, unkey_key]
        rw [hC', key, mul_right_inj' (mul_ne_zero hu hv)]

/-! ### The kept rows -/

/-- An invariant that every step of `foldIdx` keeps gives what it implies at the end. -/
theorem foldIdx_of_inv {α β : Type} {as : Array α} {init : β} {f : β → α → ℕ → β}
    {Q : β → Prop} (P : ℕ → β → Prop) (h0 : P 0 init)
    (hs : ∀ i (hi : i < as.size) acc, P i acc → P (i + 1) (f acc as[i] i))
    (hQ : ∀ acc, P as.size acc → Q acc) : Q (Opt.foldIdx as init f) :=
  hQ _ (Opt.foldIdx_induction P h0 hs)

/-- The key of each row is `0 = 0` or the key of some row that `keep` keeps. -/
theorem _root_.Clap.Opt.Duplicates.keep_covers [Fact p.Prime] (rows : Opt.Rows p) :
    ∀ i (hi : i < rows.rows.size), (Opt.Duplicates.keyOf rows.rows[i]).trivial = true ∨
      ∃ j ∈ Opt.Duplicates.keep rows, ∃ hj : j < rows.rows.size,
        Opt.Duplicates.keyOf rows.rows[j] = Opt.Duplicates.keyOf rows.rows[i] := by
  unfold Opt.Duplicates.keep
  refine foldIdx_of_inv
    (Q := fun (r : Std.HashSet (Opt.Duplicates.Key p) × Array ℕ) ↦ ∀ i (hi : i < rows.rows.size),
      (Opt.Duplicates.keyOf rows.rows[i]).trivial = true ∨ ∃ j ∈ r.2, ∃ hj : j < rows.rows.size,
        Opt.Duplicates.keyOf rows.rows[j] = Opt.Duplicates.keyOf rows.rows[i])
    (fun n (r : Std.HashSet (Opt.Duplicates.Key p) × Array ℕ) ↦
      (∀ k, r.1.contains k = true → ∃ j ∈ r.2, ∃ hj : j < rows.rows.size,
        Opt.Duplicates.keyOf rows.rows[j] = k) ∧
      ∀ i (hi : i < rows.rows.size), i < n → (Opt.Duplicates.keyOf rows.rows[i]).trivial = true ∨
        ∃ j ∈ r.2, ∃ hj : j < rows.rows.size,
          Opt.Duplicates.keyOf rows.rows[j] = Opt.Duplicates.keyOf rows.rows[i]) ?_ ?_ ?_
  · refine ⟨fun k hk ↦ ?_, fun i _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true] at hk
  · intro i hi acc ⟨hseen, hcov⟩
    obtain ⟨seen, kept⟩ := acc
    dsimp only at hseen hcov ⊢
    split
    · rename_i ht
      refine ⟨hseen, fun i' hi' hlt ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
      · exact hcov i' hi' hlt
      · exact Or.inl ht
    · rename_i ht
      rw [show seen.containsThenInsert (Opt.Duplicates.keyOf rows.rows[i]) =
          (seen.contains (Opt.Duplicates.keyOf rows.rows[i]),
            seen.insert (Opt.Duplicates.keyOf rows.rows[i])) from
        Prod.ext Std.HashSet.containsThenInsert_fst Std.HashSet.containsThenInsert_snd]
      dsimp only
      have hmem : ∀ j ∈ kept, j ∈ (if seen.contains (Opt.Duplicates.keyOf rows.rows[i]) = true
          then kept else kept.push i) := by
        intro j hj
        split
        · exact hj
        · exact Array.mem_push_of_mem _ hj
      have hself : ∃ j ∈ (if seen.contains (Opt.Duplicates.keyOf rows.rows[i]) = true then kept
          else kept.push i), ∃ hj : j < rows.rows.size,
            Opt.Duplicates.keyOf rows.rows[j] = Opt.Duplicates.keyOf rows.rows[i] := by
        split
        · rename_i hc
          obtain ⟨j, hj, hjs, hk⟩ := hseen _ hc
          exact ⟨j, hj, hjs, hk⟩
        · exact ⟨i, Array.mem_push_self, hi, rfl⟩
      refine ⟨fun k hk ↦ ?_, fun i' hi' hlt ↦ ?_⟩
      · rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hk
        rcases hk with hk | hk
        · rw [← eq_of_beq hk]
          exact hself
        · obtain ⟨j, hj, hjs, hk'⟩ := hseen k hk
          exact ⟨j, hmem j hj, hjs, hk'⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
        · rcases hcov i' hi' hlt with h | ⟨j, hj, hjs, hk⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, hmem j hj, hjs, hk⟩
        · exact Or.inr hself
  · exact fun r h i hi ↦ h.2 i hi hi

/-- `select` lists in order the rows at the indices of `kept`, skipping indices past the end. -/
theorem _root_.Clap.Opt.Rows.toList_select (rows : Opt.Rows p) (kept : Array ℕ) :
    (rows.select kept).1.rows.toList = kept.toList.filterMap (rows.rows[·]?) := by
  unfold Opt.Rows.select
  dsimp only
  refine foldIdx_of_inv
    (Q := fun (out : Array (NormalQuadratic p)) ↦
      out.toList = kept.toList.filterMap (rows.rows[·]?))
    (fun i (out : Array (NormalQuadratic p)) ↦
      out.toList = (kept.toList.take i).filterMap (rows.rows[·]?)) ?_ ?_ ?_
  · simp only [Array.emptyWithCapacity_eq, Array.toList_empty, List.take_zero,
      List.filterMap_nil]
  · intro i hi out hout
    rw [List.take_add_one, List.filterMap_append, ← hout]
    split <;> simp_all only [Array.toList_push, Array.length_toList, getElem?_pos,
      Array.getElem_toList, Option.toList_some, Option.some.injEq, List.filterMap_cons_some,
      List.filterMap_nil, getElem?_eq_none_iff, not_lt, getElem?_neg, List.filterMap_cons_none,
      List.append_nil]
  · intro out h
    rwa [List.take_of_length_le (by simp only [Array.length_toList, Std.le_refl])] at h

/-- A row is in `select` exactly when it is at some index of `kept`. -/
theorem _root_.Clap.Opt.Rows.mem_select {rows : Opt.Rows p} {kept : Array ℕ}
    {q : NormalQuadratic p} :
    q ∈ (rows.select kept).1.rows ↔ ∃ j ∈ kept, rows.rows[j]? = some q := by
  rw [← Array.mem_toList_iff, Opt.Rows.toList_select, List.mem_filterMap]
  simp only [Array.mem_toList_iff]

/-- `select` gives at most one row per index of `kept`. -/
theorem _root_.Clap.Opt.Rows.size_select_le (rows : Opt.Rows p) (kept : Array ℕ) :
    (rows.select kept).1.rows.size ≤ kept.size := by
  show (rows.select kept).1.rows.toList.length ≤ kept.toList.length
  rw [Opt.Rows.toList_select]
  exact List.length_filterMap_le ..

/-! ### The record's fields -/

/-- A witness of the output is a witness of the input. -/
theorem _root_.Clap.Opt.Duplicates.sound [Fact p.Prime] {rows : Opt.Rows p} :
    ∀ w, (Opt.Duplicates.run rows).1.Sat w → rows.Sat w := by
  intro w ⟨h0, hrows⟩
  refine ⟨h0, fun q hq ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hq
  refine (Opt.Duplicates.holds_keyOf h0 _).mp ?_
  rcases Opt.Duplicates.keep_covers rows i hi with ht | ⟨j, hj, hjs, hk⟩
  · exact Opt.Duplicates.Key.holds_of_trivial ht
  · rw [← hk]
    exact (Opt.Duplicates.holds_keyOf h0 _).mpr
      (hrows _ (Opt.Rows.mem_select.mpr ⟨j, hj, Array.getElem?_eq_getElem hjs⟩))

/-- A witness of the input gives one of the output through the wire map. -/
theorem _root_.Clap.Opt.Duplicates.complete [Fact p.Prime] {rows : Opt.Rows p} :
    ∀ w, rows.Sat w → (Opt.Duplicates.run rows).1.Sat (w ∘ (Opt.Duplicates.run rows).2.wire) := by
  intro w ⟨h0, hrows⟩
  refine ⟨h0, fun q hq ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Opt.Rows.mem_select.mp hq
  exact hrows q (Array.mem_of_getElem? hj)

/-- On well formed rows the output is well formed. -/
theorem _root_.Clap.Opt.Duplicates.wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    (Opt.Duplicates.run rows).1.WF := by
  refine ⟨hwf.1, fun q hq ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Opt.Rows.mem_select.mp hq
  exact hwf.2 q (Array.mem_of_getElem? hj)

/-- `run` adds no row. -/
theorem _root_.Clap.Opt.Duplicates.rows_size_le [Fact p.Prime] (rows : Opt.Rows p) :
    (Opt.Duplicates.run rows).1.rows.size ≤ rows.rows.size := by
  refine (Opt.Rows.size_select_le rows _).trans ?_
  unfold Opt.Duplicates.keep
  refine foldIdx_of_inv
    (Q := fun (r : Std.HashSet (Opt.Duplicates.Key p) × Array ℕ) ↦ r.2.size ≤ rows.rows.size)
    (fun n (r : Std.HashSet (Opt.Duplicates.Key p) × Array ℕ) ↦ r.2.size ≤ n) (Nat.zero_le _)
    ?_ fun _ h ↦ h
  intro i hi acc h
  obtain ⟨seen, kept⟩ := acc
  dsimp only at h ⊢
  split
  · exact Nat.le_succ_of_le h
  · rw [show seen.containsThenInsert (Opt.Duplicates.keyOf rows.rows[i]) =
        (seen.contains (Opt.Duplicates.keyOf rows.rows[i]),
          seen.insert (Opt.Duplicates.keyOf rows.rows[i])) from
      Prod.ext Std.HashSet.containsThenInsert_fst Std.HashSet.containsThenInsert_snd]
    dsimp only
    split
    · exact Nat.le_succ_of_le h
    · rw [Array.size_push]
      exact Nat.succ_le_succ h

end Clap.SoundComplete
