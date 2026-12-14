import Clap.SoundComplete.Stages.Lowering

/-! The wires `compact` keeps, how it renames them, and the facts that make it a rows pass. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Marking the used wires -/

/-- Marking the key of each element of `l` marks the entries at those keys and keeps the rest. -/
theorem getElem?_foldl_setTrue {α : Type} (key : α → ℕ) (g : Array Bool → α → Array Bool)
    (hg : ∀ u x, g u x = u.setIfInBounds (key x) true) :
    ∀ (l : List α) (used : Array Bool) (k : ℕ),
      (l.foldl g used)[k]? = used[k]?.map (· || l.any (key · == k))
  | [], used, k => by
    simp only [List.foldl_nil, List.any_nil, Bool.or_false, Option.map_id_fun', id_eq]
  | x :: xs, used, k => by
    rw [List.foldl_cons, getElem?_foldl_setTrue key g hg xs, hg, Array.getElem?_setIfInBounds]
    by_cases h : key x = k
    · subst h
      by_cases hk : key x < used.size
      · simp only [↓reduceIte, hk, Option.map_some, Bool.true_or, List.any_cons, BEq.rfl,
          Bool.or_true, getElem?_pos]
      · simp only [↓reduceIte, hk, Option.map_none, List.any_cons, BEq.rfl, Bool.true_or,
          Bool.or_true, not_false_eq_true, getElem?_neg]
    · rw [if_neg h]
      simp only [List.any_cons, beq_false_of_ne h, Bool.false_or]

/-- Marking each of `lo, …, hi - 1` marks the entries in that range and keeps the rest. -/
theorem getElem?_foldRange_setTrue (lo hi : ℕ) (used : Array Bool) (k : ℕ) :
    (Opt.foldRange lo hi used fun used i ↦ used.setIfInBounds i true)[k]? =
      used[k]?.map (· || decide (lo ≤ k ∧ k < hi)) := by
  have key : ∀ n i (u : Array Bool), hi - i = n →
      (Opt.foldRange.go hi (fun used i ↦ used.setIfInBounds i true) i u)[k]? =
        u[k]?.map (· || decide (i ≤ k ∧ k < hi)) := by
    intro n
    induction n with
    | zero =>
      intro i u hn
      rw [Opt.foldRange.go, if_neg (by omega)]
      have h : ¬(i ≤ k ∧ k < hi) := by omega
      simp only [h, decide_false, Bool.or_false, Option.map_id_fun', id_eq]
    | succ n ih =>
      intro i u hn
      rw [Opt.foldRange.go, if_pos (by omega), ih (i + 1) _ (by omega),
        Array.getElem?_setIfInBounds]
      by_cases hik : i = k
      · subst hik
        have hi' : i < hi := by omega
        by_cases hk : i < u.size
        · rw [if_pos rfl, if_pos hk, Array.getElem?_eq_getElem hk]
          simp only [Option.map_some, Bool.true_or, decide_eq_true (And.intro (Nat.le_refl i) hi'),
            Bool.or_true]
        · rw [if_pos rfl, if_neg hk, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
          rfl
      · rw [if_neg hik]
        have h : decide (i + 1 ≤ k ∧ k < hi) = decide (i ≤ k ∧ k < hi) := by
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          omega
        rw [h]
  exact key _ lo used rfl

/-- Marking the wires of each row in turn marks the wires of every row and keeps the rest. -/
theorem getElem?_foldIdx_mark (rowsArr : Array (NormalQuadratic p)) (init : Array Bool)
    (step : Array Bool → NormalQuadratic p → ℕ → Array Bool)
    (hstep : ∀ u q i k, (step u q i)[k]? = u[k]?.map (· || (q.A ++ q.B ++ q.C).any (·.1 == k)))
    (k : ℕ) :
    (Opt.foldIdx rowsArr init step)[k]? =
      init[k]?.map (· || rowsArr.any fun q ↦ (q.A ++ q.B ++ q.C).any (·.1 == k)) := by
  have h := Opt.foldIdx_induction (as := rowsArr) (init := init) (f := step)
    (fun i u ↦ u[k]? = init[k]?.map
      (· || (rowsArr.toList.take i).any fun q ↦ (q.A ++ q.B ++ q.C).any (·.1 == k)))
    (by simp only [List.take_zero, List.append_assoc, List.any_append, List.any_nil,
      Bool.or_false, Option.map_id_fun', id_eq]) fun i hi u hu ↦ by
      rw [hstep, hu, Option.map_map, List.take_add_one, List.any_append]
      simp only [List.any_append, Bool.or_assoc, List.append_assoc, Function.comp_def,
        Array.length_toList, hi, getElem?_pos, Array.getElem_toList, Option.toList_some,
        List.any_cons, List.any_nil, Bool.or_false]
  rw [h, List.take_of_length_le (by simp only [Array.length_toList, Std.le_refl]),
    Array.any_toList]

/-! ### The indices of the true entries -/

/-- `trueIndices U` lists the indices below `n` where `P` holds when `U` reads `P` below `n`. -/
theorem _root_.Clap.Opt.toList_trueIndices {n : ℕ} {P : ℕ → Bool} (U : Array Bool)
    (hU : ∀ k, U[k]? = if k < n then some (P k) else none) :
    (Opt.trueIndices U).toList = (List.range n).filter P := by
  have hs : U.size = n := by
    rcases Nat.lt_trichotomy U.size n with h | h | h
    · have := hU U.size
      rw [Array.getElem?_eq_none (le_refl _), if_pos h] at this
      cases this
    · exact h
    · have := hU n
      rw [Array.getElem?_eq_getElem h, if_neg (lt_irrefl n)] at this
      cases this
  have h := Opt.foldIdx_induction (as := U) (init := (#[] : Array ℕ))
    (f := fun out b i ↦ if b then out.push i else out)
    (fun i out ↦ out.toList = (List.range i).filter P) rfl fun i hi out hw ↦ by
      have hPi : U[i] = P i := by
        have := hU i
        rw [Array.getElem?_eq_getElem hi, if_pos (hs ▸ hi)] at this
        exact Option.some.inj this
      rw [List.range_succ, List.filter_append]
      by_cases hp : P i <;> simp only [hPi, hp, ↓reduceIte, Array.toList_push, hw,
        List.filter_cons_of_pos, List.filter_nil, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.append_nil]
  rw [Opt.trueIndices, h, hs]

/-- `trueIndices U` lists in order the indices of the true entries of `U`. -/
theorem _root_.Clap.Opt.toList_trueIndices_self (U : Array Bool) :
    (Opt.trueIndices U).toList = (List.range U.size).filter (U[·]?.getD false) :=
  Opt.toList_trueIndices U fun k ↦ by
    split_ifs with hk
    · rw [Array.getElem?_eq_getElem hk, Option.getD_some]
    · exact Array.getElem?_eq_none (Nat.le_of_not_lt hk)

/-- An index is in `trueIndices U` exactly when its entry is true. -/
theorem _root_.Clap.Opt.mem_trueIndices {U : Array Bool} {j : ℕ} :
    j ∈ Opt.trueIndices U ↔ U[j]? = some true := by
  rw [← Array.mem_toList_iff, Opt.toList_trueIndices_self, List.mem_filter, List.mem_range]
  by_cases hj : j < U.size
  · rw [Array.getElem?_eq_getElem hj, Option.getD_some, Option.some_inj]
    exact and_iff_right hj
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
    exact iff_of_false (fun h ↦ hj h.1) nofun

/-- `trueIndices U` has at most one index per entry of `U`. -/
theorem _root_.Clap.Opt.size_trueIndices_le {U : Array Bool} :
    (Opt.trueIndices U).size ≤ U.size := by
  rw [← Array.length_toList, Opt.toList_trueIndices_self]
  exact (List.length_filter_le ..).trans (List.length_range ..).le

/-! ### The kept wires -/

/-- `kept` lists in order the wires below `numWires` that are ONE, an input or in some row. -/
theorem _root_.Clap.Opt.Compact.toList_kept (rows : Opt.Rows p) :
    (Opt.Compact.kept rows).toList = (List.range rows.numWires).filter
      (fun k ↦ decide (k ≤ rows.numInputs) ||
        rows.rows.any fun q ↦ (q.A ++ q.B ++ q.C).any (·.1 == k)) := by
  unfold Opt.Compact.kept
  dsimp only
  refine Opt.toList_trueIndices _ fun k ↦ ?_
  rw [getElem?_foldIdx_mark _ _ _ ?hstep, getElem?_foldRange_setTrue, Array.getElem?_replicate]
  · split_ifs with hk <;> simp only [List.append_assoc, List.any_append, zero_le,
      Order.lt_add_one_iff, true_and, Option.map_some, Bool.false_or, Option.map_none]
  case hstep =>
    intro u q i k
    rw [getElem?_foldl_setTrue Prod.fst _ ?g1, getElem?_foldl_setTrue Prod.fst _ ?g2,
      getElem?_foldl_setTrue Prod.fst _ ?g3]
    · simp only [Option.map_map, Function.comp_def, Bool.or_assoc, List.append_assoc,
        List.any_append]
    all_goals intro u x; rfl

/-- `kept` is strictly increasing. -/
theorem _root_.Clap.Opt.Compact.pairwise_kept (rows : Opt.Rows p) :
    (Opt.Compact.kept rows).toList.Pairwise (· < ·) := by
  rw [Opt.Compact.toList_kept]
  exact List.pairwise_lt_range.filter _

/-- Every kept wire is below `numWires`. -/
theorem _root_.Clap.Opt.Compact.getElem_kept_lt {rows : Opt.Rows p} {j : ℕ}
    (hj : j < (Opt.Compact.kept rows).size) : (Opt.Compact.kept rows)[j] < rows.numWires := by
  have h : (Opt.Compact.kept rows)[j] ∈ (Opt.Compact.kept rows).toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hj)
  rw [Opt.Compact.toList_kept, List.mem_filter, List.mem_range] at h
  exact h.1

/-- Two kept wires compare as their indices in `kept` do. -/
theorem _root_.Clap.Opt.Compact.getElem_kept_lt_iff {rows : Opt.Rows p} {a b : ℕ}
    (ha : a < (Opt.Compact.kept rows).size) (hb : b < (Opt.Compact.kept rows).size) :
    (Opt.Compact.kept rows)[a] < (Opt.Compact.kept rows)[b] ↔ a < b := by
  have hs := List.pairwise_iff_getElem.mp (Opt.Compact.pairwise_kept rows)
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · exact hab
    · exact absurd h (lt_irrefl _)
    · exact absurd (hs b a hb ha hab) (Nat.lt_asymm h)
  · exact hs a b ha hb

/-- When the inputs fit, ONE and each input stay at their own index in `kept`. -/
theorem _root_.Clap.Opt.Compact.getElem?_kept_input {rows : Opt.Rows p}
    (h : rows.numInputs < rows.numWires) {i : ℕ} (hi : i ≤ rows.numInputs) :
    (Opt.Compact.kept rows)[i]? = some i := by
  have hk : (Opt.Compact.kept rows).toList = List.range (rows.numInputs + 1) ++
      ((List.range (rows.numWires - (rows.numInputs + 1))).map
        ((rows.numInputs + 1) + ·)).filter (fun k ↦ decide (k ≤ rows.numInputs) ||
          rows.rows.any fun q ↦ (q.A ++ q.B ++ q.C).any (·.1 == k)) := by
    rw [Opt.Compact.toList_kept]
    conv_lhs => rw [show rows.numWires = (rows.numInputs + 1) +
      (rows.numWires - (rows.numInputs + 1)) by omega]
    rw [List.range_add, List.filter_append]
    congr 1
    apply List.filter_eq_self.mpr
    intro k hk
    rw [List.mem_range] at hk
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (by omega)
  rw [← Array.getElem?_toList, hk, List.getElem?_append_left
    (by simp only [List.length_range, Order.lt_add_one_iff]; omega),
    List.getElem?_range (by omega)]

/-- A wire of some row that is below `numWires` is kept. -/
theorem _root_.Clap.Opt.Compact.mem_kept_of_mem_row {rows : Opt.Rows p} {q : NormalQuadratic p}
    (hq : q ∈ rows.rows) {t : ℕ × ZMod p} (ht : t ∈ q.A ++ q.B ++ q.C)
    (hlt : t.1 < rows.numWires) : t.1 ∈ Opt.Compact.kept rows := by
  rw [← Array.mem_toList_iff, Opt.Compact.toList_kept, List.mem_filter, List.mem_range]
  refine ⟨hlt, ?_⟩
  simp only [Bool.or_eq_true, ← Array.any_toList, List.any_eq_true, Array.mem_toList_iff,
    beq_iff_eq]
  exact Or.inr ⟨q, hq, t, ht, rfl⟩

/-- In well formed rows every wire of every row is below `numWires`. -/
theorem _root_.Clap.Opt.Rows.WF.lt_numWires [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {q : NormalQuadratic p} (hq : q ∈ rows.rows) {t : ℕ × ZMod p}
    (ht : t ∈ q.A ++ q.B ++ q.C) : t.1 < rows.numWires := by
  obtain ⟨hA, hB, hC⟩ := hwf.2 q hq
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact (hA.2 t ht).1
    · exact (hB.2 t ht).1
  · exact (hC.2 t ht).1

/-- In well formed rows every wire of every row is at some index of `kept`. -/
theorem _root_.Clap.Opt.Compact.exists_kept_of_mem_row [Fact p.Prime] {rows : Opt.Rows p}
    (hwf : rows.WF) {q : NormalQuadratic p} (hq : q ∈ rows.rows) {t : ℕ × ZMod p}
    (ht : t ∈ q.A ++ q.B ++ q.C) :
    ∃ j, ∃ hj : j < (Opt.Compact.kept rows).size, (Opt.Compact.kept rows)[j] = t.1 := by
  obtain ⟨j, hj, h⟩ := Array.mem_iff_getElem.mp
    (Opt.Compact.mem_kept_of_mem_row hq ht (hwf.lt_numWires hq ht))
  exact ⟨j, hj, h⟩

/-! ### Renaming the wires -/

/-- Looking up the kept wire at `j` in `kept` gives `j`. -/
theorem _root_.Clap.Opt.Compact.idxOf?_kept {rows : Opt.Rows p} {j : ℕ}
    (hj : j < (Opt.Compact.kept rows).size) :
    (Opt.Compact.kept rows).idxOf? (Opt.Compact.kept rows)[j] = some j := by
  unfold Array.idxOf?
  rw [(Array.finIdxOf?_eq_some_iff (a := (Opt.Compact.kept rows)[j]) (i := ⟨j, hj⟩)).mpr
    ⟨rfl, fun j' hj' ↦ ?_⟩]
  · rfl
  · exact Nat.ne_of_lt ((Opt.Compact.getElem_kept_lt_iff j'.2 hj).mpr hj')

/-- `embed` gives the kept wire at `j` the value of wire `j`. -/
theorem _root_.Clap.Opt.Compact.embed_kept {rows : Opt.Rows p} {j : ℕ}
    (hj : j < (Opt.Compact.kept rows).size) (w : ℕ → ZMod p) :
    Opt.Compact.embed rows w (Opt.Compact.kept rows)[j] = w j := by
  unfold Opt.Compact.embed
  rw [Opt.Compact.idxOf?_kept hj]

/-- `run` renames the wires of each row by a map that sends the kept wire at `j` to `j`. -/
theorem _root_.Clap.Opt.Compact.run_rows (rows : Opt.Rows p) :
    ∃ f : ℕ → ℕ, (∀ j (hj : j < (Opt.Compact.kept rows).size), f (Opt.Compact.kept rows)[j] = j) ∧
      (Opt.Compact.run rows).1.rows = rows.rows.map fun q ↦
        ⟨q.A.map fun t ↦ (f t.1, t.2), q.B.map fun t ↦ (f t.1, t.2),
          q.C.map fun t ↦ (f t.1, t.2)⟩ := by
  refine ⟨fun k ↦ (Opt.foldIdx (Opt.Compact.kept rows) (Array.replicate rows.numWires 0)
    fun index w j ↦ index.set! w j)[k]?.getD k, fun j hj ↦ ?_, ?_⟩
  · have h := Opt.foldIdx_induction (as := Opt.Compact.kept rows)
      (init := Array.replicate rows.numWires 0) (f := fun index w j ↦ index.set! w j)
      (fun i index ↦ index.size = rows.numWires ∧ ∀ j' (hj' : j' < (Opt.Compact.kept rows).size),
        j' < i → index[(Opt.Compact.kept rows)[j']]? = some j')
      ⟨by simp only [Array.size_replicate], fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      fun i hi index ⟨hsz, hidx⟩ ↦ ⟨by simp only [Array.set!_eq_setIfInBounds,
        Array.size_setIfInBounds, hsz], fun j' hj' hlt ↦ by
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        rcases Nat.lt_or_ge j' i with h | h
        · rw [if_neg (Nat.ne_of_gt ((Opt.Compact.getElem_kept_lt_iff hj' hi).mpr h)),
            hidx j' hj' h]
        · obtain rfl : j' = i := by omega
          rw [if_pos rfl, if_pos (hsz ▸ Opt.Compact.getElem_kept_lt hi)]⟩
    dsimp only
    rw [h.2 j hj hj]
    rfl
  · unfold Opt.Compact.run
    dsimp only
    rw [Opt.mapLoop_eq]

/-- Evaluating a form with its wires renamed by `f` is evaluating it under `w ∘ f`. -/
theorem evalCoeffs_map_wire [Fact p.Prime] (w : ℕ → ZMod p) (f : ℕ → ℕ) :
    ∀ a : Coefficients p, evalCoeffs w (a.map fun t ↦ (f t.1, t.2)) = evalCoeffs (w ∘ f) a
  | [] => rfl
  | (i, v) :: a => by
    simp only [List.map_cons, evalCoeffs, evalCoeffs_map_wire w f a, Function.comp_apply]

/-! ### The record's fields -/

/-- On well formed rows a witness of the output gives one of the input through `embed`. -/
theorem _root_.Clap.Opt.Compact.sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ w, (Opt.Compact.run rows).1.Sat w → rows.Sat (Opt.Compact.embed rows w) := by
  intro w h
  obtain ⟨f, hf, hrows⟩ := Opt.Compact.run_rows rows
  have h0 := Opt.Compact.getElem?_kept_input hwf.1 (Nat.zero_le _)
  obtain ⟨h0', h0''⟩ := Array.getElem?_eq_some_iff.mp h0
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [← h0'', Opt.Compact.embed_kept h0']
    exact h.1
  · have hq' := h.2 _ (by rw [hrows]; exact Array.mem_map_of_mem hq)
    have key : ∀ t ∈ q.A ++ q.B ++ q.C, Opt.Compact.embed rows w t.1 = (w ∘ f) t.1 := by
      intro t ht
      obtain ⟨j, hj, hjt⟩ := Opt.Compact.exists_kept_of_mem_row hwf hq ht
      rw [← hjt, Opt.Compact.embed_kept hj, Function.comp_apply, hf j hj]
    unfold NormalQuadratic.Holds at hq' ⊢
    dsimp only at hq'
    rw [evalCoeffs_map_wire, evalCoeffs_map_wire, evalCoeffs_map_wire] at hq'
    rw [evalCoeffs_congr fun t ht ↦ key t (List.mem_append_left _ (List.mem_append_left _ ht)),
      evalCoeffs_congr fun t ht ↦ key t (List.mem_append_left _ (List.mem_append_right _ ht)),
      evalCoeffs_congr fun t ht ↦ key t (List.mem_append_right _ ht)]
    exact hq'

/-- On well formed rows a witness of the input gives one of the output through the wire map. -/
theorem _root_.Clap.Opt.Compact.complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ w, rows.Sat w → (Opt.Compact.run rows).1.Sat (w ∘ (Opt.Compact.run rows).2.wire) := by
  intro w h
  obtain ⟨f, hf, hrows⟩ := Opt.Compact.run_rows rows
  have hwire : ∀ j, (Opt.Compact.run rows).2.wire j = (Opt.Compact.kept rows)[j]?.getD j :=
    fun _ ↦ rfl
  refine ⟨?_, fun q' hq' ↦ ?_⟩
  · rw [Function.comp_apply, hwire, Opt.Compact.getElem?_kept_input hwf.1 (Nat.zero_le _)]
    exact h.1
  · rw [hrows] at hq'
    obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hq'
    have key : ∀ t ∈ q.A ++ q.B ++ q.C,
        ((w ∘ (Opt.Compact.run rows).2.wire) ∘ f) t.1 = w t.1 := by
      intro t ht
      obtain ⟨j, hj, hjt⟩ := Opt.Compact.exists_kept_of_mem_row hwf hq ht
      rw [← hjt, Function.comp_apply, Function.comp_apply, hf j hj, hwire,
        Array.getElem?_eq_getElem hj]
      rfl
    have hq := h.2 q hq
    unfold NormalQuadratic.Holds at hq ⊢
    dsimp only
    rw [evalCoeffs_map_wire, evalCoeffs_map_wire, evalCoeffs_map_wire,
      evalCoeffs_congr fun t ht ↦ key t (List.mem_append_left _ (List.mem_append_left _ ht)),
      evalCoeffs_congr fun t ht ↦ key t (List.mem_append_left _ (List.mem_append_right _ ht)),
      evalCoeffs_congr fun t ht ↦ key t (List.mem_append_right _ ht)]
    exact hq

/-- When the inputs fit, `embed` keeps ONE and the inputs. -/
theorem _root_.Clap.Opt.Compact.back_inputs {rows : Opt.Rows p}
    (h : rows.numInputs < rows.numWires) :
    ∀ w : ℕ → ZMod p, ∀ i ≤ rows.numInputs, Opt.Compact.embed rows w i = w i := by
  intro w i hi
  obtain ⟨hi', hk⟩ := Array.getElem?_eq_some_iff.mp (Opt.Compact.getElem?_kept_input h hi)
  calc Opt.Compact.embed rows w i = Opt.Compact.embed rows w (Opt.Compact.kept rows)[i] := by
        rw [hk]
    _ = w i := Opt.Compact.embed_kept hi' w

/-- When the inputs fit, the wire map keeps ONE and the inputs. -/
theorem _root_.Clap.Opt.Compact.wire_inputs {rows : Opt.Rows p}
    (h : rows.numInputs < rows.numWires) :
    ∀ j ≤ rows.numInputs, (Opt.Compact.run rows).2.wire j = j := by
  intro j hj
  show (Opt.Compact.kept rows)[j]?.getD j = j
  rw [Opt.Compact.getElem?_kept_input h hj]
  rfl

/-- Each output wire comes from an input wire. -/
theorem _root_.Clap.Opt.Compact.wire_lt {rows : Opt.Rows p} :
    ∀ j < (Opt.Compact.run rows).1.numWires, (Opt.Compact.run rows).2.wire j < rows.numWires := by
  intro j hj
  have hj' : j < (Opt.Compact.kept rows).size := hj
  show (Opt.Compact.kept rows)[j]?.getD j < rows.numWires
  rw [Array.getElem?_eq_getElem hj']
  exact Opt.Compact.getElem_kept_lt hj'

/-- On well formed rows the output is well formed. -/
theorem _root_.Clap.Opt.Compact.wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    (Opt.Compact.run rows).1.WF := by
  obtain ⟨f, hf, hrows⟩ := Opt.Compact.run_rows rows
  have hcan : ∀ q ∈ rows.rows, ∀ a : Coefficients p, CanonicalOver rows.numWires a →
      (∀ t ∈ a, t ∈ q.A ++ q.B ++ q.C) →
      CanonicalOver (Opt.Compact.kept rows).size (a.map fun t ↦ (f t.1, t.2)) := by
    intro q hq a ha hsub
    have hk : ∀ t ∈ a, ∃ j, ∃ hj : j < (Opt.Compact.kept rows).size,
        (Opt.Compact.kept rows)[j] = t.1 :=
      fun t ht ↦ Opt.Compact.exists_kept_of_mem_row hwf hq (hsub t ht)
    refine ⟨?_, fun t' ht' ↦ ?_⟩
    · unfold SortedCoeffs
      rw [List.pairwise_map]
      refine ha.1.imp_of_mem fun {t s} ht hs hts ↦ ?_
      obtain ⟨j, hj, hjt⟩ := hk t ht
      obtain ⟨k, hk', hks⟩ := hk s hs
      dsimp only
      rw [← hjt, ← hks, hf j hj, hf k hk']
      exact (Opt.Compact.getElem_kept_lt_iff hj hk').mp (by rw [hjt, hks]; exact hts)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      obtain ⟨j, hj, hjt⟩ := hk t ht
      refine ⟨?_, (ha.2 t ht).2⟩
      show f t.1 < (Opt.Compact.kept rows).size
      rw [← hjt, hf j hj]
      exact hj
  refine ⟨?_, fun q' hq' ↦ ?_⟩
  · obtain ⟨hlt, -⟩ :=
      Array.getElem?_eq_some_iff.mp (Opt.Compact.getElem?_kept_input hwf.1 (le_refl _))
    exact hlt
  · rw [hrows] at hq'
    obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hq'
    obtain ⟨hA, hB, hC⟩ := hwf.2 q hq
    exact ⟨hcan q hq _ hA fun t ht ↦ List.mem_append_left _ (List.mem_append_left _ ht),
      hcan q hq _ hB fun t ht ↦ List.mem_append_left _ (List.mem_append_right _ ht),
      hcan q hq _ hC fun t ht ↦ List.mem_append_right _ ht⟩

/-- `run` adds no wire. -/
theorem _root_.Clap.Opt.Compact.numWires_le (rows : Opt.Rows p) :
    (Opt.Compact.run rows).1.numWires ≤ rows.numWires := by
  show (Opt.Compact.kept rows).toList.length ≤ rows.numWires
  rw [Opt.Compact.toList_kept]
  exact (List.length_filter_le ..).trans (List.length_range ..).le

/-- `run` adds no row. -/
theorem _root_.Clap.Opt.Compact.rows_size_le (rows : Opt.Rows p) :
    (Opt.Compact.run rows).1.rows.size ≤ rows.rows.size := by
  obtain ⟨f, -, hrows⟩ := Opt.Compact.run_rows rows
  exact le_of_eq (by rw [hrows, Array.size_map])

end Clap.SoundComplete
