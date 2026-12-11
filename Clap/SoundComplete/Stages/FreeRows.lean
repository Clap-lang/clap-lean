import Clap.SoundComplete.Stages.Compact
import Clap.SoundComplete.Stages.Duplicates

/-! The rows `freeRows` drops, how `extend` solves them, and the facts that make it a rows pass. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Values under one changed wire -/

/-- The value of `a` reads `f` only at the wires of `a`. -/
theorem termsValue_congr {f g : ℕ → ZMod p} {a : Coefficients p} (h : ∀ t ∈ a, f t.1 = g t.1) :
    termsValue f a = termsValue g a := by
  unfold termsValue
  rw [List.map_congr_left fun t ht ↦ by rw [h t ht]]

/-- Changing a wire that is not in `a` keeps the value of `a`. -/
theorem termsValue_update_of_not_mem (f : ℕ → ZMod p) {v : ℕ} (x : ZMod p) {a : Coefficients p}
    (h : ∀ t ∈ a, t.1 ≠ v) : termsValue (Function.update f v x) a = termsValue f a :=
  termsValue_congr fun t ht ↦ Function.update_of_ne (h t ht) x f

/-- In sorted terms with the term `(v, c)`, moving `v` from 0 to `x` adds `c * x` to the value. -/
theorem termsValue_update (f : ℕ → ZMod p) {v : ℕ} (x : ZMod p) {c : ZMod p} :
    ∀ {a : Coefficients p}, a.Pairwise (fun s t ↦ s.1 < t.1) → (v, c) ∈ a →
      termsValue (Function.update f v x) a = termsValue (Function.update f v 0) a + c * x
  | [], _, h => by simp only [List.not_mem_nil] at h
  | (i, d) :: a, hs, h => by
    rw [List.pairwise_cons] at hs
    rw [termsValue_cons, termsValue_cons]
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hne : ∀ t ∈ a, t.1 ≠ v := fun t ht ↦ Nat.ne_of_gt (hs.1 t ht)
      rw [termsValue_update_of_not_mem f x hne, termsValue_update_of_not_mem f 0 hne]
      simp only [Function.update_self]
      ring
    · have hi : i ≠ v := Nat.ne_of_lt (hs.1 _ h)
      rw [termsValue_update f x hs.2 h]
      simp only [Function.update_of_ne hi]
      ring

/-- The value of `A * B - C` for the row `q` under `w`. -/
def rowValue [Fact p.Prime] (q : NormalQuadratic p) (w : ℕ → ZMod p) : ZMod p :=
  evalCoeffs w q.A * evalCoeffs w q.B - evalCoeffs w q.C

/-- A row holds exactly when its value is 0. -/
theorem holds_iff_rowValue [Fact p.Prime] {q : NormalQuadratic p} {w : ℕ → ZMod p} :
    q.Holds w ↔ rowValue q w = 0 := by
  unfold NormalQuadratic.Holds rowValue
  rw [sub_eq_zero]

/-- The wire of each term of `A`, `B` and `C`. -/
def rowWires (q : NormalQuadratic p) : List ℕ := (q.A ++ q.B ++ q.C).map (·.1)

/-- The value of a row reads `f` only at its wires. -/
theorem rowValue_congr [Fact p.Prime] {q : NormalQuadratic p} {f g : ℕ → ZMod p}
    (h : ∀ i ∈ rowWires q, f i = g i) : rowValue q f = rowValue q g := by
  have hm : ∀ t ∈ q.A ++ q.B ++ q.C, f t.1 = g t.1 := fun t ht ↦ h _ (List.mem_map_of_mem ht)
  unfold rowValue
  simp only [evalCoeffs_eq_termsValue]
  rw [termsValue_congr fun t ht ↦ hm t (List.mem_append_left _ (List.mem_append_left _ ht)),
    termsValue_congr fun t ht ↦ hm t (List.mem_append_left _ (List.mem_append_right _ ht)),
    termsValue_congr fun t ht ↦ hm t (List.mem_append_right _ ht)]

/-- When ONE is 1 the value of `q` is affine in wire `v` with a nonzero slope. -/
def SolvableIn [Fact p.Prime] (q : NormalQuadratic p) (v : ℕ) : Prop :=
  ∃ s ≠ 0, ∀ w : ℕ → ZMod p, w 0 = 1 → ∀ x,
    rowValue q (Function.update w v x) = rowValue q (Function.update w v 0) + s * x

/-- A row is solvable only in its own wires. -/
theorem mem_rowWires_of_solvableIn [Fact p.Prime] {q : NormalQuadratic p} {v : ℕ}
    (h : SolvableIn q v) : v ∈ rowWires q := by
  by_contra hn
  obtain ⟨s, hs, h⟩ := h
  have key : ∀ x, rowValue q (Function.update (fun _ ↦ 1) v x) = rowValue q (fun _ ↦ 1) := by
    intro x
    refine rowValue_congr fun i hi ↦ ?_
    have hiv : i ≠ v := fun e ↦ hn (e ▸ hi)
    exact Function.update_of_ne hiv _ _
  have := h (fun _ ↦ 1) rfl 1
  rw [key, key, mul_one] at this
  exact hs (by linear_combination -this)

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

/-! ### The free wire of a row -/

/-- `freeWire?` gives a wire past `n` whose count is 1. -/
theorem _root_.Clap.Opt.FreeRows.lt_of_freeWire? [Fact p.Prime] {n : ℕ} {count : Array ℕ}
    {q : NormalQuadratic p} {v : ℕ} (h : Opt.FreeRows.freeWire? n count q = some v) :
    n < v ∧ count[v]?.getD 0 = 1 := by
  unfold Opt.FreeRows.freeWire? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have := List.find?_some ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have := List.find?_some ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.1.1

/-- The row is solvable in the wire that `freeWire?` gives. -/
theorem _root_.Clap.Opt.FreeRows.solvableIn_of_freeWire? [Fact p.Prime] {n : ℕ}
    {count : Array ℕ} {q : NormalQuadratic p} {v : ℕ}
    (h : Opt.FreeRows.freeWire? n count q = some v) : SolvableIn q v := by
  have hv0 : 0 ≠ v := by have := (Opt.FreeRows.lt_of_freeWire? h).1; omega
  unfold Opt.FreeRows.freeWire? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i L hL
      obtain ⟨⟨u, c⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hmem := List.mem_of_find?_eq_some ht
      refine ⟨c, ne_zero_of_mem_canonical _ hmem, fun w h0 x ↦ ?_⟩
      have key : ∀ y, rowValue q (Function.update w u y) =
          termsValue (Function.update w u y) (Opt.canonical L) := by
        intro y
        have h0' : Function.update w u y 0 = 1 := by
          rw [Function.update_of_ne hv0]
          exact h0
        unfold rowValue
        rw [termsValue_canonical, termsValue_linearForm? h0' hL, termsValue_canonical,
          termsValue_canonical, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
          evalCoeffs_eq_termsValue]
      rw [key, key, termsValue_update _ _ (sortedCoeffs_canonical L) hmem]
    · obtain ⟨⟨u, c⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hmem := List.mem_of_find?_eq_some ht
      have hp := List.find?_some ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.any_eq_false] at hp
      have hA : ∀ t ∈ Opt.canonical q.A, t.1 ≠ u := fun t ht ↦ hp.1.2 t ht
      have hB : ∀ t ∈ Opt.canonical q.B, t.1 ≠ u := fun t ht ↦ hp.2 t ht
      refine ⟨-c, neg_ne_zero.mpr (ne_zero_of_mem_canonical _ hmem), fun w _ x ↦ ?_⟩
      have e : ∀ f : ℕ → ZMod p, rowValue q f = termsValue f (Opt.canonical q.A) *
          termsValue f (Opt.canonical q.B) - termsValue f (Opt.canonical q.C) := by
        intro f
        unfold rowValue
        simp only [evalCoeffs_eq_termsValue, termsValue_canonical]
      rw [e, e, termsValue_update_of_not_mem _ _ hA, termsValue_update_of_not_mem _ _ hA,
        termsValue_update_of_not_mem _ _ hB, termsValue_update_of_not_mem _ _ hB,
        termsValue_update _ _ (sortedCoeffs_canonical q.C) hmem]
      ring

/-! ### Solving a row for its free wire -/

/-- `solve` is `f 0 / (f 0 - f 1)`, where `f x` is the row's value with `v` at `x`. -/
theorem _root_.Clap.Opt.FreeRows.solve_eq [Fact p.Prime] (q : NormalQuadratic p) (v : ℕ)
    (values : Array (ZMod p)) :
    Opt.FreeRows.solve q v values =
      rowValue q (Function.update (fun i ↦ values[i]?.getD 0) v 0) /
        (rowValue q (Function.update (fun i ↦ values[i]?.getD 0) v 0) -
          rowValue q (Function.update (fun i ↦ values[i]?.getD 0) v 1)) := by
  have e : ∀ x, (fun i ↦ if (i == v) = true then x else values[i]?.getD 0) =
      Function.update (fun i ↦ values[i]?.getD 0) v x := by
    intro x
    funext i
    simp only [Function.update_apply, beq_iff_eq]
  unfold Opt.FreeRows.solve rowValue
  dsimp only
  rw [e, e]

/-- When ONE is 1 and the row is solvable in `v`, `solve` makes its value 0. -/
theorem _root_.Clap.Opt.FreeRows.rowValue_solve [Fact p.Prime] {q : NormalQuadratic p} {v : ℕ}
    {values : Array (ZMod p)} (hs : SolvableIn q v) (h0 : values[0]?.getD 0 = 1) :
    rowValue q (Function.update (fun i ↦ values[i]?.getD 0) v
      (Opt.FreeRows.solve q v values)) = 0 := by
  obtain ⟨s, hs0, hs⟩ := hs
  rw [hs _ h0, Opt.FreeRows.solve_eq, hs _ h0 1]
  have hd : rowValue q (Function.update (fun i ↦ values[i]?.getD 0) v 0) -
      (rowValue q (Function.update (fun i ↦ values[i]?.getD 0) v 0) + s * 1) = -s := by ring
  rw [hd]
  field_simp
  ring

/-- Writing `solve` at a wire the row is solvable in makes it hold when ONE is 1. -/
theorem _root_.Clap.Opt.FreeRows.holds_set_solve [Fact p.Prime] {q : NormalQuadratic p} {v : ℕ}
    {values : Array (ZMod p)} (w : ℕ → ZMod p) (hs : SolvableIn q v)
    (h0 : values[0]?.getD 0 = 1) (hq : ∀ i ∈ rowWires q, i < values.size) :
    q.Holds fun i ↦ (values.set! v (Opt.FreeRows.solve q v values))[i]?.getD (w i) := by
  rw [holds_iff_rowValue]
  have hv : v < values.size := hq v (mem_rowWires_of_solvableIn hs)
  rw [rowValue_congr (g := Function.update (fun i ↦ values[i]?.getD 0) v
    (Opt.FreeRows.solve q v values)) ?_]
  · exact Opt.FreeRows.rowValue_solve hs h0
  · intro i hi
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Function.update_apply]
    by_cases h : i = v
    · subst h
      simp only [↓reduceIte, hv, Option.getD_some]
    · simp only [Ne.symm h, ↓reduceIte, h, Array.getElem?_eq_getElem (hq i hi), Option.getD_some]

/-! ### The wires of a row, once each -/

/-- The stamping fold of `wiresOf` lists each wire once and stamps exactly the listed wires. -/
theorem foldl_stamp {stamp : ℕ} (g : List ℕ × Array ℕ → ℕ × ZMod p → List ℕ × Array ℕ)
    (hg : ∀ (acc : List ℕ × Array ℕ) (t : ℕ × ZMod p),
      g acc t = if (acc.2[t.1]?.getD 0 == stamp) = true then (acc.1, acc.2)
      else (t.1 :: acc.1, acc.2.setIfInBounds t.1 stamp)) :
    ∀ (a : Coefficients p) (acc : List ℕ × Array ℕ), (∀ t ∈ a, t.1 < acc.2.size) →
      acc.1.Nodup → (∀ i : ℕ, acc.2[i]? = some stamp ↔ i ∈ acc.1) →
      (a.foldl g acc).2.size = acc.2.size ∧ (a.foldl g acc).1.Nodup ∧
        (∀ i : ℕ, (a.foldl g acc).2[i]? = some stamp ↔ i ∈ (a.foldl g acc).1) ∧
        (∀ i, i ∈ (a.foldl g acc).1 ↔ i ∈ acc.1 ∨ i ∈ a.map (·.1)) ∧
        (∀ i : ℕ, (a.foldl g acc).2[i]? = acc.2[i]? ∨ (a.foldl g acc).2[i]? = some stamp)
  | [], acc, _, hn, hm => ⟨rfl, hn, hm,
    fun i ↦ by simp only [List.foldl_nil, List.map_nil, List.not_mem_nil, or_false],
    fun i ↦ Or.inl rfl⟩
  | t :: a, acc, ha, hn, hm => by
    rw [List.foldl_cons]
    have ht : t.1 < acc.2.size := ha t (List.mem_cons_self ..)
    have ha' : ∀ s ∈ a, s.1 < acc.2.size := fun s hs ↦ ha s (List.mem_cons_of_mem _ hs)
    by_cases hs : acc.2[t.1]? = some stamp
    · have heq : g acc t = acc := by
        rw [hg, if_pos (by rw [hs]; simp only [Option.getD_some, BEq.rfl])]
      rw [heq]
      obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_stamp g hg a acc ha' hn hm
      refine ⟨h1, h2, h3, fun i ↦ ?_, h5⟩
      rw [h4 i, List.map_cons, List.mem_cons]
      have := (hm t.1).mp hs
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl this
        · exact Or.inr h
    · have hnot : t.1 ∉ acc.1 := fun h ↦ hs ((hm _).mpr h)
      have heq : g acc t = (t.1 :: acc.1, acc.2.setIfInBounds t.1 stamp) := by
        rw [hg, if_neg]
        rw [Array.getElem?_eq_getElem ht] at hs ⊢
        simpa only [Option.getD_some, beq_iff_eq, Option.some.injEq] using hs
      rw [heq]
      have hsz : (acc.2.setIfInBounds t.1 stamp).size = acc.2.size := Array.size_setIfInBounds
      have hm' : ∀ i : ℕ,
          (acc.2.setIfInBounds t.1 stamp)[i]? = some stamp ↔ i ∈ t.1 :: acc.1 := by
        intro i
        rw [Array.getElem?_setIfInBounds, List.mem_cons]
        by_cases hi : t.1 = i
        · subst hi
          simp only [↓reduceIte, ht, true_or]
        · rw [if_neg hi, hm i]
          constructor
          · exact Or.inr
          · rintro (h | h)
            · exact absurd h.symm hi
            · exact h
      obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_stamp g hg a (t.1 :: acc.1,
        acc.2.setIfInBounds t.1 stamp) (fun s hs ↦ by dsimp only; rw [hsz]; exact ha' s hs)
        (List.nodup_cons.mpr ⟨hnot, hn⟩) hm'
      refine ⟨h1.trans hsz, h2, h3, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [h4 i, List.map_cons, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      · rcases h5 i with h | h
        · rw [h, Array.getElem?_setIfInBounds]
          by_cases hi : t.1 = i
          · subst hi
            simp only [↓reduceIte, ht, or_true]
          · simp only [hi, ↓reduceIte, true_or]
        · exact Or.inr h

/-- With a stamp not in `mark`, `wiresOf` lists each wire of the row once. -/
theorem _root_.Clap.Opt.wiresOf_spec {mark : Array ℕ} {stamp : ℕ} {q : NormalQuadratic p}
    (hq : ∀ i ∈ rowWires q, i < mark.size) (hm : ∀ i : ℕ, mark[i]? ≠ some stamp) :
    (Opt.wiresOf mark stamp q).2.size = mark.size ∧ (Opt.wiresOf mark stamp q).1.Nodup ∧
      (∀ i, i ∈ (Opt.wiresOf mark stamp q).1 ↔ i ∈ rowWires q) ∧
      ∀ i : ℕ, (Opt.wiresOf mark stamp q).2[i]? = mark[i]? ∨
        (Opt.wiresOf mark stamp q).2[i]? = some stamp := by
  have hA : ∀ t ∈ q.A, t.1 < mark.size := fun t ht ↦
    hq _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ ht)))
  have hB : ∀ t ∈ q.B, t.1 < mark.size := fun t ht ↦
    hq _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ ht)))
  have hC : ∀ t ∈ q.C, t.1 < mark.size := fun t ht ↦
    hq _ (List.mem_map_of_mem (List.mem_append_right _ ht))
  unfold Opt.wiresOf
  dsimp only
  obtain ⟨a1, a2, a3, a4, a5⟩ := foldl_stamp (stamp := stamp) _ (fun _ _ ↦ rfl) q.A ([], mark)
    hA List.nodup_nil fun i ↦ by simpa only [List.not_mem_nil, iff_false, ne_eq] using hm i
  obtain ⟨b1, b2, b3, b4, b5⟩ := foldl_stamp (stamp := stamp) _ (fun _ _ ↦ rfl) q.B _
    (fun t ht ↦ by rw [a1]; exact hB t ht) a2 a3
  obtain ⟨c1, c2, c3, c4, c5⟩ := foldl_stamp (stamp := stamp) _ (fun _ _ ↦ rfl) q.C _
    (fun t ht ↦ by rw [b1, a1]; exact hC t ht) b2 b3
  refine ⟨c1.trans (b1.trans a1), c2, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [c4, b4, a4]
    simp only [List.not_mem_nil, false_or, rowWires, List.map_append, List.mem_append]
  · rcases c5 i with h | h
    · rcases b5 i with h' | h'
      · rcases a5 i with h'' | h''
        · exact Or.inl (h.trans (h'.trans h''))
        · exact Or.inr (h.trans (h'.trans h''))
      · exact Or.inr (h.trans h')
    · exact Or.inr h

/-! ### Counting the live rows of each wire -/

/-- Modifying the entries at distinct indices applies `f` once to each and keeps the rest. -/
theorem getElem?_foldl_modify (f : ℕ → ℕ) :
    ∀ (ws : List ℕ) (c : Array ℕ), ws.Nodup → ∀ k : ℕ,
      (ws.foldl (fun c i ↦ c.modify i f) c)[k]? = if k ∈ ws then c[k]?.map f else c[k]?
  | [], c, _, k => by simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | i :: ws, c, h, k => by
    rw [List.nodup_cons] at h
    rw [List.foldl_cons, getElem?_foldl_modify f ws _ h.2 k]
    simp only [Array.getElem?_modify, List.mem_cons]
    by_cases hk : k = i
    · subst hk
      simp only [h.1, ↓reduceIte, or_false]
    · simp only [Ne.symm hk, ↓reduceIte, hk, false_or]

/-- Modifying entries keeps the size. -/
theorem size_foldl_modify (f : ℕ → ℕ) :
    ∀ (ws : List ℕ) (c : Array ℕ), (ws.foldl (fun c i ↦ c.modify i f) c).size = c.size
  | [], _ => rfl
  | i :: ws, c => by rw [List.foldl_cons, size_foldl_modify f ws, Array.size_modify]

/-- The first part of a fold whose step modifies it by `f` is a fold of `modify`. -/
theorem foldl_fst_eq {β γ : Type} (f : ℕ → ℕ) (g : Array ℕ × β × γ → ℕ → Array ℕ × β × γ)
    (hg : ∀ acc i, (g acc i).1 = acc.1.modify i f) :
    ∀ (ws : List ℕ) (acc : Array ℕ × β × γ),
      (ws.foldl g acc).1 = ws.foldl (fun c i ↦ c.modify i f) acc.1
  | [], _ => rfl
  | i :: ws, acc => by rw [List.foldl_cons, List.foldl_cons, foldl_fst_eq f g hg ws, hg]

/-- The wires of row `j`, or none past the end. -/
def rowWiresAt (rows : Opt.Rows p) (j : ℕ) : List ℕ := (rows.rows[j]?.map rowWires).getD []

/-- The live rows with wire `i`. -/
def liveRows (rows : Opt.Rows p) (alive : Array Bool) (i : ℕ) : Finset ℕ :=
  (Finset.range rows.rows.size).filter fun j ↦ alive[j]? = some true ∧ i ∈ rowWiresAt rows j

/-- Marking row `j` dead removes it from the live rows of each wire. -/
theorem liveRows_set {rows : Opt.Rows p} {alive : Array Bool} (j i : ℕ) :
    liveRows rows (alive.set! j false) i = (liveRows rows alive i).erase j := by
  ext k
  simp only [liveRows, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
    Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hk : j = k
  · subst hk
    by_cases hj : j < alive.size <;>
      simp only [↓reduceIte, hj, Option.some.injEq, Bool.false_eq_true, false_and, and_false,
        ne_eq, not_true_eq_false, getElem?_pos, reduceCtorEq, not_false_eq_true, getElem?_neg,
        and_self]
  · simp only [hk, ↓reduceIte, ne_eq, Ne.symm hk, not_false_eq_true, true_and]

/-! ### The dropper's loop -/

/-- Row `j` is dead, solvable in `v` past the inputs, and `v` is in no row live or dropped later. -/
def _root_.Clap.Opt.FreeRows.DropOk [Fact p.Prime] (rows : Opt.Rows p) (alive : Array Bool)
    (dropped : Array (ℕ × ℕ)) (t j v : ℕ) : Prop :=
  alive[j]? = some false ∧ rows.numInputs < v ∧ (∃ q, rows.rows[j]? = some q ∧ SolvableIn q v) ∧
    ∀ j' : ℕ, j' ≠ j → (alive[j']? = some true ∨ ∃ s u : ℕ, t < s ∧ dropped[s]? = some (j', u)) →
      v ∉ rowWiresAt rows j'

/-- The invariant of the loop of `drops`, over its counts, stamps, live rows and drops. -/
structure _root_.Clap.Opt.FreeRows.LoopInv [Fact p.Prime] (rows : Opt.Rows p) (count : Array ℕ)
    (alive : Array Bool) (mark : Array ℕ) (dropped : Array (ℕ × ℕ)) : Prop where
  /-- There is a count for each wire. -/
  count_size : count.size = rows.numWires
  /-- There is a stamp for each wire. -/
  mark_size : mark.size = rows.numWires
  /-- There is a live flag for each row. -/
  alive_size : alive.size = rows.rows.size
  /-- The count of each wire is at least the number of live rows with it. -/
  count_le : ∀ i < rows.numWires, (liveRows rows alive i).card ≤ count[i]?.getD 0
  /-- No wire has the stamp of a live row. -/
  mark_ne : ∀ i j : ℕ, alive[j]? = some true → mark[i]? ≠ some (rows.rows.size + j + 1)
  /-- Each drop is `DropOk`. -/
  dropOk : ∀ t j v : ℕ, dropped[t]? = some (j, v) → Opt.FreeRows.DropOk rows alive dropped t j v
  /-- Each dead row is dropped. -/
  dead : ∀ j : ℕ, alive[j]? = some false → ∃ t v : ℕ, dropped[t]? = some (j, v)

/-- On well formed rows dropping a live row by its free wire keeps the invariant. -/
theorem _root_.Clap.Opt.FreeRows.LoopInv.drop [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {count : Array ℕ} {alive : Array Bool} {mark : Array ℕ} {dropped : Array (ℕ × ℕ)}
    (h : Opt.FreeRows.LoopInv rows count alive mark dropped) {j : ℕ} {q : NormalQuadratic p}
    (hq : rows.rows[j]? = some q) (ha : alive[j]? = some true) {v : ℕ}
    (hv : Opt.FreeRows.freeWire? rows.numInputs count q = some v) :
    Opt.FreeRows.LoopInv rows
      ((Opt.wiresOf mark (rows.rows.size + j + 1) q).1.foldl (fun c i ↦ c.modify i (· - 1)) count)
      (alive.set! j false) (Opt.wiresOf mark (rows.rows.size + j + 1) q).2
      (dropped.push (j, v)) := by
  have hjm : j < rows.rows.size := (Array.getElem?_eq_some_iff.mp hq).1
  have hqm : q ∈ rows.rows := Array.mem_of_getElem? hq
  have hwires : ∀ i ∈ rowWires q, i < rows.numWires := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact hwf.lt_numWires hqm ht
  obtain ⟨hnv, hcv⟩ := Opt.FreeRows.lt_of_freeWire? hv
  have hsolv := Opt.FreeRows.solvableIn_of_freeWire? hv
  have hvq : v ∈ rowWires q := mem_rowWires_of_solvableIn hsolv
  have hja : j < alive.size := by rw [h.alive_size]; exact hjm
  obtain ⟨hms, hnd, hws, hmk⟩ := Opt.wiresOf_spec (mark := mark)
    (stamp := rows.rows.size + j + 1) (q := q) (fun i hi ↦ by rw [h.mark_size]; exact hwires i hi)
    (fun i ↦ h.mark_ne i j ha)
  have hwa : rowWiresAt rows j = rowWires q := by simp only [rowWiresAt, hq, Option.map_some,
    Option.getD_some]
  have hset : ∀ k : ℕ, (alive.set! j false)[k]? = if j = k then some false else alive[k]? := by
    intro k
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hk : j = k
    · subst hk
      rw [if_pos rfl, if_pos rfl, if_pos hja]
    · rw [if_neg hk, if_neg hk]
  have honly : ∀ j', j' ≠ j → alive[j']? = some true → v ∉ rowWiresAt rows j' := by
    intro j' hne ha' hv'
    have hj'm : j' < rows.rows.size := by
      have := (Array.getElem?_eq_some_iff.mp ha').1
      rw [h.alive_size] at this
      exact this
    have hsub : ({j, j'} : Finset ℕ) ⊆ liveRows rows alive v := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [liveRows, Finset.mem_filter, Finset.mem_range]
      rcases hk with rfl | rfl
      · exact ⟨hjm, ha, hwa ▸ hvq⟩
      · exact ⟨hj'm, ha', hv'⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at h2
    have := h.count_le v (hwires v hvq)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [size_foldl_modify, h.count_size]
  · rw [hms, h.mark_size]
  · rw [Array.size_set!, h.alive_size]
  · intro i hi
    rw [liveRows_set, getElem?_foldl_modify _ _ _ hnd]
    have hci := h.count_le i hi
    rw [Array.getElem?_eq_getElem (h.count_size ▸ hi)] at hci ⊢
    by_cases hiw : i ∈ (Opt.wiresOf mark (rows.rows.size + j + 1) q).1
    · rw [if_pos hiw]
      have hjl : j ∈ liveRows rows alive i := by
        simp only [liveRows, Finset.mem_filter, Finset.mem_range]
        exact ⟨hjm, ha, hwa ▸ (hws i).mp hiw⟩
      rw [Finset.card_erase_of_mem hjl]
      simp only [Option.getD_some, Option.map_some] at hci ⊢
      omega
    · rw [if_neg hiw]
      exact (Finset.card_erase_le).trans hci
  · intro i j' ha'
    rw [hset] at ha'
    by_cases hne : j = j'
    · rw [if_pos hne] at ha'
      cases ha'
    · rw [if_neg hne] at ha'
      rcases hmk i with hm | hm
      · rw [hm]
        exact h.mark_ne i j' ha'
      · rw [hm]
        intro e
        apply hne
        simp only [Option.some.injEq] at e
        omega
  · intro t j' v' ht
    rw [Array.getElem?_push] at ht
    split at ht
    · rename_i htn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
      refine ⟨by rw [hset, if_pos rfl], hnv, ⟨q, hq, hsolv⟩, fun k hk hl ↦ ?_⟩
      rcases hl with hl | ⟨s, u, hts, hs⟩
      · rw [hset, if_neg (Ne.symm hk)] at hl
        exact honly k hk hl
      · rw [Array.getElem?_push] at hs
        split at hs
        · omega
        · have := (Array.getElem?_eq_some_iff.mp hs).1
          omega
    · obtain ⟨hd, hin, hsq, hnot⟩ := h.dropOk t j' v' ht
      have htl : t < dropped.size := (Array.getElem?_eq_some_iff.mp ht).1
      refine ⟨?_, hin, hsq, fun k hk hl ↦ ?_⟩
      · rw [hset]
        split
        · rfl
        · exact hd
      · rcases hl with hl | ⟨s, u, hts, hs⟩
        · rw [hset] at hl
          split at hl
          · cases hl
          · exact hnot k hk (Or.inl hl)
        · rw [Array.getElem?_push] at hs
          split at hs
          · obtain ⟨hjk, -⟩ := Prod.mk.inj (Option.some.inj hs)
            exact hnot k hk (Or.inl (hjk ▸ ha))
          · exact hnot k hk (Or.inr ⟨s, u, hts, hs⟩)
  · intro k hk
    rw [hset] at hk
    split at hk
    · rename_i hjk
      exact ⟨dropped.size, v, by rw [Array.getElem?_push, if_pos rfl, hjk]⟩
    · obtain ⟨t, u, ht⟩ := h.dead k hk
      refine ⟨t, u, ?_⟩
      rw [Array.getElem?_push]
      split
      · have := (Array.getElem?_eq_some_iff.mp ht).1
        omega
      · exact ht

/-- On well formed rows `drops.go` keeps the invariant, for any stack, `rowSum` and fuel. -/
theorem _root_.Clap.Opt.FreeRows.loopInv_go [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ (fuel : ℕ) (count rowSum : Array ℕ) (alive : Array Bool) (mark : Array ℕ)
      (stack : List ℕ) (dropped : Array (ℕ × ℕ)),
      Opt.FreeRows.LoopInv rows count alive mark dropped →
      ∃ count' mark', Opt.FreeRows.LoopInv rows count'
        (Opt.FreeRows.drops.go rows count rowSum alive mark stack dropped fuel).1 mark'
        (Opt.FreeRows.drops.go rows count rowSum alive mark stack dropped fuel).2
  | 0, count, _, _, mark, _, _, h => by
    rw [Opt.FreeRows.drops.go.eq_1]
    exact ⟨count, mark, h⟩
  | fuel + 1, count, _, _, mark, [], _, h => by
    rw [Opt.FreeRows.drops.go.eq_2]
    exact ⟨count, mark, h⟩
  | fuel + 1, count, rowSum, alive, mark, j :: rest, dropped, h => by
    rw [Opt.FreeRows.drops.go.eq_3]
    split
    · rename_i q hq ha
      split
      · rename_i v hv
        split
        · rename_i ws mark' hw
          split
          · rename_i count' rowSum' stack' hf
            have ha' : alive[j]? = some true := by
              rcases Option.getD_eq_iff.mp ha with h' | ⟨-, h'⟩
              · exact h'
              · cases h'
            have hd := h.drop hwf hq ha' hv
            rw [hw] at hd
            have hc : count' = ws.foldl (fun c i ↦ c.modify i (· - 1)) count :=
              (congrArg Prod.fst hf).symm.trans
                (foldl_fst_eq (· - 1) _ (fun ⟨c, b, s⟩ i ↦ by dsimp only; split <;> rfl) ws _)
            rw [← hc] at hd
            exact Opt.FreeRows.loopInv_go hwf fuel _ _ _ _ _ _ hd
      · exact Opt.FreeRows.loopInv_go hwf fuel _ _ _ _ _ _ h
    · exact Opt.FreeRows.loopInv_go hwf fuel _ _ _ _ _ _ h

/-- On well formed rows the first loop of `drops` sets up the invariant, with every row live. -/
theorem _root_.Clap.Opt.FreeRows.loopInv_init [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    (g : Array ℕ × Array ℕ × Array ℕ → NormalQuadratic p → ℕ → Array ℕ × Array ℕ × Array ℕ)
    (hg : ∀ acc q j, (g acc q j).1 =
        (Opt.wiresOf acc.2.2 (j + 1) q).1.foldl (fun c i ↦ c.modify i (· + 1)) acc.1 ∧
      (g acc q j).2.2 = (Opt.wiresOf acc.2.2 (j + 1) q).2) :
    Opt.FreeRows.LoopInv rows
      (Opt.foldIdx rows.rows (Array.replicate rows.numWires 0, Array.replicate rows.numWires 0,
        Array.replicate rows.numWires 0) g).1
      (Array.replicate rows.rows.size true)
      (Opt.foldIdx rows.rows (Array.replicate rows.numWires 0, Array.replicate rows.numWires 0,
        Array.replicate rows.numWires 0) g).2.2 #[] := by
  obtain ⟨hcs, hms, hmle, hcnt⟩ := foldIdx_of_inv (as := rows.rows)
    (init := (Array.replicate rows.numWires 0, Array.replicate rows.numWires 0,
      Array.replicate rows.numWires 0)) (f := g)
    (Q := fun (s : Array ℕ × Array ℕ × Array ℕ) ↦ s.1.size = rows.numWires ∧
      s.2.2.size = rows.numWires ∧ (∀ i e : ℕ, s.2.2[i]? = some e → e ≤ rows.rows.size) ∧
      ∀ i < rows.numWires,
        ((Finset.range rows.rows.size).filter fun j ↦ i ∈ rowWiresAt rows j).card ≤ s.1[i]?.getD 0)
    (fun k (s : Array ℕ × Array ℕ × Array ℕ) ↦ s.1.size = rows.numWires ∧
      s.2.2.size = rows.numWires ∧ (∀ i e : ℕ, s.2.2[i]? = some e → e ≤ k) ∧
      ∀ i < rows.numWires,
        ((Finset.range k).filter fun j ↦ i ∈ rowWiresAt rows j).card ≤ s.1[i]?.getD 0)
    ⟨Array.size_replicate, Array.size_replicate, fun i e h ↦ by
      rw [Array.getElem?_replicate] at h
      split at h <;> simp_all only [Prod.forall, Option.some.injEq, Std.le_refl, not_lt,
        reduceCtorEq],
      fun i _ ↦ by simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_le]⟩
    (fun k hk s hP ↦ by
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hP
      have hqm : s.1.size = rows.numWires := hs1
      obtain ⟨hc1, hc2⟩ := hg s rows.rows[k] k
      have hwq : ∀ i ∈ rowWires rows.rows[k], i < s.2.2.size := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
        rw [hs2]
        exact hwf.lt_numWires (Array.getElem_mem hk) ht
      obtain ⟨hms, hnd, hws, hmk⟩ := Opt.wiresOf_spec (stamp := k + 1) hwq fun i h ↦ by
        have := hs3 i _ h
        omega
      refine ⟨by rw [hc1, size_foldl_modify, hs1], by rw [hc2, hms, hs2], fun i e h ↦ ?_,
        fun i hi ↦ ?_⟩
      · rw [hc2] at h
        rcases hmk i with h' | h'
        · have := hs3 i e (h'.symm.trans h)
          omega
        · rw [h'] at h
          cases h
          exact le_refl _
      · rw [hc1, getElem?_foldl_modify _ _ _ hnd, Finset.range_add_one, Finset.filter_insert]
        have hwa : rowWiresAt rows k = rowWires rows.rows[k] := by
          simp only [rowWiresAt, Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
        have hc := hs4 i hi
        rw [Array.getElem?_eq_getElem (hqm ▸ hi)] at hc ⊢
        simp only [Option.getD_some] at hc
        split
        · rename_i hiw
          rw [if_pos ((hws i).mpr (hwa ▸ hiw)), Finset.card_insert_of_notMem
            (fun h ↦ Finset.notMem_range_self (Finset.mem_filter.mp h).1)]
          simp only [Option.map_some, Option.getD_some]
          omega
        · rename_i hiw
          rw [if_neg fun h ↦ hiw (hwa ▸ (hws i).mp h)]
          simpa only [Option.getD_some, ge_iff_le] using hc)
    fun _ h ↦ h
  refine ⟨hcs, hms, Array.size_replicate, fun i hi ↦ ?_, fun i j _ h ↦ ?_, fun t j v h ↦ ?_,
    fun j h ↦ ?_⟩
  · have he : liveRows rows (Array.replicate rows.rows.size true) i =
        (Finset.range rows.rows.size).filter fun j ↦ i ∈ rowWiresAt rows j := by
      unfold liveRows
      refine Finset.filter_congr fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp only [Array.getElem?_replicate, hj, ↓reduceIte, true_and]
    rw [he]
    exact hcnt i hi
  · have := hmle i _ h
    omega
  · simp only [List.size_toArray, List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
      reduceCtorEq] at h
  · rw [Array.getElem?_replicate] at h
    split at h <;> simp only [Option.some.injEq, Bool.true_eq_false, reduceCtorEq] at h

/-- On well formed rows the invariant holds at the end of `drops`. -/
theorem _root_.Clap.Opt.FreeRows.drops_spec [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∃ count mark, Opt.FreeRows.LoopInv rows count (Opt.FreeRows.drops rows).1 mark
      (Opt.FreeRows.drops rows).2 := by
  unfold Opt.FreeRows.drops
  dsimp only
  exact Opt.FreeRows.loopInv_go hwf _ _ _ _ _ _ _
    (Opt.FreeRows.loopInv_init hwf _ fun _ _ _ ↦ ⟨rfl, rfl⟩)

/-! ### The extended witness -/

/-- A property that every step of `foldRange` keeps holds at its end. -/
theorem foldRange_induction {β : Type} (P : ℕ → β → Prop) {n : ℕ} {init : β} {f : β → ℕ → β}
    (h0 : P 0 init) (hs : ∀ k acc, k < n → P k acc → P (k + 1) (f acc k)) :
    P n (Opt.foldRange 0 n init f) := by
  have key : ∀ d i acc, n - i = d → i ≤ n → P i acc → P n (Opt.foldRange.go n f i acc) := by
    intro d
    induction d with
    | zero =>
      intro i acc hd hi hp
      rw [Opt.foldRange.go, if_neg (by omega)]
      rwa [show n = i by omega]
    | succ d ih =>
      intro i acc hd hi hp
      rw [Opt.foldRange.go, if_pos (by omega)]
      exact ih (i + 1) _ (by omega) (by omega) (hs i acc (by omega) hp)
  exact key _ 0 init rfl (Nat.zero_le _) h0

/-- Pushing `w i` for each `i` below `n` gives the first `n` values of `w`. -/
theorem foldRange_push (w : ℕ → ZMod p) (n : ℕ) :
    (Opt.foldRange 0 n #[] fun a i ↦ a.push (w i)).size = n ∧
      ∀ i : ℕ, (Opt.foldRange 0 n #[] fun a i ↦ a.push (w i))[i]? =
        if i < n then some (w i) else none := by
  refine foldRange_induction (fun k (a : Array (ZMod p)) ↦ a.size = k ∧
    ∀ i : ℕ, a[i]? = if i < k then some (w i) else none)
    ⟨rfl, fun i ↦ by simp only [List.size_toArray, List.length_nil, not_lt_zero,
      not_false_eq_true, getElem?_neg, ↓reduceIte]⟩ ?_
  intro k a _ ⟨hs, ha⟩
  refine ⟨by rw [Array.size_push, hs], fun i ↦ ?_⟩
  rw [Array.getElem?_push, hs, ha]
  by_cases h : i = k
  · subst h
    simp only [↓reduceIte, lt_add_iff_pos_right, Order.lt_one_iff]
  · by_cases h' : i < k
    · simp only [h, ↓reduceIte, h', show i < k + 1 by omega]
    · simp only [h, ↓reduceIte, h', show ¬i < k + 1 by omega]

/-- On well formed rows `extend` keeps the inputs and extends a witness of the kept rows to all. -/
theorem _root_.Clap.Opt.FreeRows.extend_spec [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    (w : ℕ → ZMod p) :
    (∀ i ≤ rows.numInputs, Opt.FreeRows.extend rows w i = w i) ∧
      (w 0 = 1 → (∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
        (Opt.FreeRows.drops rows).1[j]? = some true → q.Holds w) →
        rows.Sat (Opt.FreeRows.extend rows w)) := by
  obtain ⟨count, mark, h⟩ := Opt.FreeRows.drops_spec hwf
  have hn : rows.numInputs < rows.numWires := hwf.1
  obtain ⟨hV1, hV2⟩ := foldRange_push w rows.numWires
  unfold Opt.FreeRows.extend
  dsimp only
  generalize (Opt.FreeRows.drops rows).1 = alive at h ⊢
  generalize (Opt.FreeRows.drops rows).2 = ds at h ⊢
  have hwires : ∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
      ∀ i ∈ rowWires q, i < rows.numWires := by
    intro j q hq i hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact hwf.lt_numWires (Array.mem_of_getElem? hq) ht
  have hwa : ∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
      rowWiresAt rows j = rowWires q := by
    intro j q hq
    simp only [rowWiresAt, hq, Option.map_some, Option.getD_some]
  suffices hP : ∀ res : Array (ZMod p), res.size = rows.numWires ∧
      (∀ i ≤ rows.numInputs, res[i]? = some (w i)) ∧
      (w 0 = 1 → (∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
          alive[j]? = some true → q.Holds w) →
        ∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
          (alive[j]? = some true ∨ ∃ t u : ℕ, ds.size - ds.size ≤ t ∧ ds[t]? = some (j, u)) →
            q.Holds fun i ↦ res[i]?.getD (w i)) →
      (∀ i ≤ rows.numInputs, res[i]?.getD (w i) = w i) ∧
        (w 0 = 1 → (∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
            alive[j]? = some true → q.Holds w) →
          rows.Sat fun i ↦ res[i]?.getD (w i)) by
    refine hP _ (foldRange_induction (fun k (values : Array (ZMod p)) ↦
      values.size = rows.numWires ∧ (∀ i ≤ rows.numInputs, values[i]? = some (w i)) ∧
      (w 0 = 1 → (∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
          alive[j]? = some true → q.Holds w) →
        ∀ (j : ℕ) (q : NormalQuadratic p), rows.rows[j]? = some q →
          (alive[j]? = some true ∨ ∃ t u : ℕ, ds.size - k ≤ t ∧ ds[t]? = some (j, u)) →
            q.Holds fun i ↦ values[i]?.getD (w i))) ?_ ?_)
    · refine ⟨hV1, fun i hi ↦ by rw [hV2, if_pos (by omega)], fun h0 hk j q hq hl ↦ ?_⟩
      have he : (fun i ↦ (Opt.foldRange 0 rows.numWires #[] fun a i ↦ a.push (w i))[i]?.getD
          (w i)) = w := by
        funext i
        rw [hV2]
        split <;> rfl
      rw [he]
      rcases hl with hl | ⟨t, u, ht, hd⟩
      · exact hk j q hq hl
      · have := (Array.getElem?_eq_some_iff.mp hd).1
        omega
    · intro k values hk ⟨hsz, hin, hhold⟩
      have ht : ds.size - 1 - k < ds.size := by omega
      obtain ⟨⟨jt, vt⟩, hds⟩ : ∃ d, ds[ds.size - 1 - k]? = some d :=
        ⟨_, Array.getElem?_eq_getElem ht⟩
      obtain ⟨-, hnv, ⟨qt, hqt, hsolv⟩, hnot⟩ := h.dropOk _ _ _ hds
      rw [hds]
      dsimp only
      rw [hqt]
      dsimp only
      have hset : ∀ i, i ≠ vt → (values.set! vt (Opt.FreeRows.solve qt vt values))[i]? =
          values[i]? := by
        intro i hi
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (Ne.symm hi)]
      refine ⟨by rw [Array.size_set!, hsz], fun i hi ↦ by rw [hset i (by omega), hin i hi],
        fun h0 hkept j q hq hl ↦ ?_⟩
      by_cases hj : j = jt
      · subst hj
        obtain rfl := Option.some.inj (hq.symm.trans hqt)
        refine Opt.FreeRows.holds_set_solve w hsolv ?_ fun i hi ↦ hsz ▸ hwires j q hq i hi
        rw [hin 0 (Nat.zero_le _), Option.getD_some, h0]
      · have hl' : alive[j]? = some true ∨
            ∃ t u : ℕ, ds.size - 1 - k < t ∧ ds[t]? = some (j, u) := by
          rcases hl with hl | ⟨t, u, hts, hd⟩
          · exact Or.inl hl
          · refine Or.inr ⟨t, u, ?_, hd⟩
            rcases Nat.lt_or_ge (ds.size - 1 - k) t with h' | h'
            · exact h'
            · have : t = ds.size - 1 - k := by omega
              subst this
              rw [hds] at hd
              exact absurd (Prod.mk.inj (Option.some.inj hd)).1.symm hj
        have hvt := hnot j hj hl'
        rw [hwa j q hq] at hvt
        refine (holds_congr fun t ht ↦ ?_).mpr (hhold h0 hkept j q hq ?_)
        · have hi : t.1 ∈ rowWires q := List.mem_map_of_mem ht
          rw [hset t.1 fun e ↦ hvt (e ▸ hi)]
        · rcases hl' with hl' | ⟨t, u, hts, hd⟩
          · exact Or.inl hl'
          · exact Or.inr ⟨t, u, by omega, hd⟩
  intro res ⟨hsz, hin, hhold⟩
  refine ⟨fun i hi ↦ by rw [hin i hi, Option.getD_some], fun h0 hkept ↦ ⟨?_, fun q hq ↦ ?_⟩⟩
  · show res[0]?.getD (w 0) = 1
    rw [hin 0 (Nat.zero_le _), Option.getD_some, h0]
  · obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hq
    refine hhold h0 hkept j q hj ?_
    have hja : j < alive.size := by
      rw [h.alive_size]
      exact (Array.getElem?_eq_some_iff.mp hj).1
    rcases hb : alive[j] with _ | _
    · obtain ⟨t, u, hd⟩ := h.dead j (by rw [Array.getElem?_eq_getElem hja, hb])
      exact Or.inr ⟨t, u, by omega, hd⟩
    · exact Or.inl (by rw [Array.getElem?_eq_getElem hja, hb])

/-! ### The record's fields -/

/-- On well formed rows each row that `drops` leaves live is among the kept indices. -/
theorem _root_.Clap.Opt.FreeRows.mem_kept [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} (hj : (Opt.FreeRows.drops rows).1[j]? = some true) :
    j ∈ Opt.foldIdx (Opt.FreeRows.drops rows).1 #[] fun kept a j ↦
      if a then kept.push j else kept := by
  obtain ⟨count, mark, h⟩ := Opt.FreeRows.drops_spec hwf
  rw [← Array.mem_toList_iff, toList_foldIdx_push_if (n := rows.rows.size)
    (P := fun j ↦ (Opt.FreeRows.drops rows).1[j]?.getD false)]
  · have := (Array.getElem?_eq_some_iff.mp hj).1
    rw [h.alive_size] at this
    simp only [List.mem_filter, List.mem_range, this, hj, Option.getD_some, and_self]
  · intro k
    split
    · rename_i hk
      rw [Array.getElem?_eq_getElem (by rw [h.alive_size]; exact hk), Option.getD_some]
    · rename_i hk
      rw [Array.getElem?_eq_none (by rw [h.alive_size]; omega)]

/-- On well formed rows a witness of the output gives one of the input through `extend`. -/
theorem _root_.Clap.Opt.FreeRows.sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ w, (Opt.FreeRows.run rows).1.Sat w → rows.Sat (Opt.FreeRows.extend rows w) := by
  intro w ⟨h0, hrows⟩
  exact (Opt.FreeRows.extend_spec hwf w).2 h0 fun j q hq ha ↦
    hrows q (Opt.Rows.mem_select.mpr ⟨j, Opt.FreeRows.mem_kept hwf ha, hq⟩)

/-- A witness of the input gives one of the output through the wire map. -/
theorem _root_.Clap.Opt.FreeRows.complete [Fact p.Prime] {rows : Opt.Rows p} :
    ∀ w, rows.Sat w → (Opt.FreeRows.run rows).1.Sat (w ∘ (Opt.FreeRows.run rows).2.wire) := by
  intro w ⟨h0, hrows⟩
  refine ⟨h0, fun q hq ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Opt.Rows.mem_select.mp hq
  exact hrows q (Array.mem_of_getElem? hj)

/-- On well formed rows `extend` keeps ONE and the inputs. -/
theorem _root_.Clap.Opt.FreeRows.back_inputs [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ w, ∀ i ≤ rows.numInputs, Opt.FreeRows.extend rows w i = w i :=
  fun w ↦ (Opt.FreeRows.extend_spec hwf w).1

/-- On well formed rows the output is well formed. -/
theorem _root_.Clap.Opt.FreeRows.wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    (Opt.FreeRows.run rows).1.WF := by
  refine ⟨hwf.1, fun q hq ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Opt.Rows.mem_select.mp hq
  exact hwf.2 q (Array.mem_of_getElem? hj)

/-- On well formed rows `run` adds no row. -/
theorem _root_.Clap.Opt.FreeRows.rows_size_le [Fact p.Prime] {rows : Opt.Rows p}
    (hwf : rows.WF) : (Opt.FreeRows.run rows).1.rows.size ≤ rows.rows.size := by
  obtain ⟨count, mark, h⟩ := Opt.FreeRows.drops_spec hwf
  refine (Opt.Rows.size_select_le rows _).trans (le_of_le_of_eq ?_ h.alive_size)
  refine foldIdx_of_inv (Q := fun (kept : Array ℕ) ↦ kept.size ≤ (Opt.FreeRows.drops rows).1.size)
    (fun n (kept : Array ℕ) ↦ kept.size ≤ n) (Nat.zero_le _) ?_ fun _ h ↦ h
  intro i hi kept hk
  split
  · rw [Array.size_push]
    exact Nat.succ_le_succ hk
  · exact Nat.le_succ_of_le hk

end Clap.SoundComplete
