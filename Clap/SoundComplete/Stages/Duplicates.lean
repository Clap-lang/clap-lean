import Clap.SoundComplete.Stages.Lowering
import Clap.SoundComplete.Stages.Forms

/-! The keys of the rows, the rows `duplicates` keeps, and the facts that make it a rows pass. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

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

/-- Every input witness satisfies the rows kept by `duplicates` through the wire map. -/
theorem _root_.Clap.Opt.Duplicates.complete [Fact p.Prime] {rows : Opt.Rows p} :
    ∀ w, rows.Sat w → (Opt.Duplicates.run rows).1.Sat (w ∘ (Opt.Duplicates.run rows).2.wire) :=
  fun _ ↦ Opt.Rows.select_sat

end Clap.SoundComplete
