import Clap.SoundComplete.Stages.Cfold
import Clap.SoundComplete.Stages.Forms
import Clap.SoundComplete.Stages.LoweringValues

/-! S5, the lowering. The rows hold under `w` exactly when the system holds on the trace that `w`
gives the slots. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-- The row `A * B = C` holds under `w`. -/
def _root_.Clap.ConstraintSystem.NormalQuadratic.Holds [Fact p.Prime] (q : NormalQuadratic p)
    (w : ℕ → ZMod p) : Prop :=
  evalCoeffs w q.A * evalCoeffs w q.B = evalCoeffs w q.C

/-- `w` gives ONE the value 1 and satisfies every row. -/
def _root_.Clap.Opt.Rows.Sat [Fact p.Prime] (rows : Opt.Rows p) (w : ℕ → ZMod p) : Prop :=
  w 0 = 1 ∧ ∀ q ∈ rows.rows, q.Holds w

/-- A sorted side whose wires are below `n` has at most `n` terms. -/
theorem length_le_of_sorted {n : ℕ} {a : Coefficients p} (hs : SortedCoeffs a)
    (hlt : ∀ t ∈ a, t.1 < n) : a.length ≤ n := by
  have hnd : (a.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h ↦ Nat.ne_of_lt h) hs)
  have hsub : a.map Prod.fst ⊆ List.range n := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hlt t ht)
  have h := (List.subperm_of_subset hnd hsub).length_le
  rwa [List.length_map, List.length_range] at h

/-- The inputs fit after ONE and every side of every row is canonical over the wires. -/
def _root_.Clap.Opt.Rows.WF [Fact p.Prime] (rows : Opt.Rows p) : Prop :=
  rows.numInputs < rows.numWires ∧ ∀ q ∈ rows.rows,
    CanonicalOver rows.numWires q.A ∧ CanonicalOver rows.numWires q.B ∧
      CanonicalOver rows.numWires q.C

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

/-- A witness of the rows gives one of the selected rows through the wire map. -/
theorem _root_.Clap.Opt.Rows.select_sat [Fact p.Prime] {rows : Opt.Rows p} {kept : Array ℕ}
    {w : ℕ → ZMod p} (h : rows.Sat w) :
    (rows.select kept).1.Sat (w ∘ (rows.select kept).2.wire) := by
  obtain ⟨h0, hrows⟩ := h
  refine ⟨h0, fun q hq ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Opt.Rows.mem_select.mp hq
  exact hrows q (Array.mem_of_getElem? hj)

/-- The rows that `select` keeps of well formed rows are well formed. -/
theorem _root_.Clap.Opt.Rows.select_wf [Fact p.Prime] {rows : Opt.Rows p} {kept : Array ℕ}
    (hwf : rows.WF) : (rows.select kept).1.WF := by
  refine ⟨hwf.1, fun q hq ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Opt.Rows.mem_select.mp hq
  exact hwf.2 q (Array.mem_of_getElem? hj)

/-- `select` gives at most one row per index of `kept`. -/
theorem _root_.Clap.Opt.Rows.size_select_le (rows : Opt.Rows p) (kept : Array ℕ) :
    (rows.select kept).1.rows.size ≤ kept.size := by
  show (rows.select kept).1.rows.toList.length ≤ kept.toList.length
  rw [Opt.Rows.toList_select]
  exact List.length_filterMap_le ..

/-- The trace that wires `1 … numVars` hold. -/
def traceOfWires (w : ℕ → ZMod p) (numVars : ℕ) : Array (ZMod p) :=
  Array.ofFn fun i : Fin numVars ↦ w (i + 1)

/-- A lowering gives one shaped row per assertion, which holds under `w` exactly when the
assertion is zero on the trace of `w`. -/
private theorem lowerRows_rowsOK [Fact p.Prime] {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows)
    {w : ℕ → ZMod p} (hw : w 0 = 1) :
    rows.size = cs.eq0s.size ∧
      RowsOK cs.σ numVars (traceStore (traceOfWires w numVars)) w cs.eq0s rows := by
  obtain ⟨-, -, -, -, st, hlow, hs, rfl⟩ := lowerRows_ok h
  have hΓ : ∀ i < numVars, (traceStore (traceOfWires w numVars))[i]? = some (w (i + 1)) := by
    intro i hi
    rw [getElem?_traceStore]
    simp only [traceOfWires, Array.size_ofFn, hi, getElem?_pos, Array.getElem_ofFn]
  exact lowerAssertions_ok numVars hw hΓ cs.eq0s 0 {} st hlow hs clean_empty
    (fun ref f h ↦ by simp at h) rfl (fun j row h ↦ by simp at h) (Nat.zero_le _)

/-- The lowered rows hold under `w` exactly when ONE is 1 and the system holds on the trace of
`w`. -/
theorem lowerRows_sat [Fact p.Prime] {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows)
    (w : ℕ → ZMod p) :
    Opt.Rows.Sat ⟨numVars + 1, nPub + nPrv, rows⟩ w ↔
      w 0 = 1 ∧ cs.Sat (traceOfWires w numVars) := by
  unfold Opt.Rows.Sat ConstraintSystem.Sat
  refine and_congr_right fun hρ ↦ ?_
  obtain ⟨hsize, hok⟩ := lowerRows_rowsOK h hρ
  constructor
  · intro hall e he
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp he
    have hj' : j < rows.size := by
      have := (Array.getElem?_eq_some_iff.mp hj).1
      omega
    obtain ⟨-, ref, v, href, hv, hiff⟩ := hok j rows[j] (Array.getElem?_eq_getElem hj')
    rw [hj, Option.some.injEq] at href
    subst href
    rw [eval_eq_evalRec (wellFormed_mem_varStore_of_evalRec_eq_some hv).1, hv,
      hiff.mp (hall _ (Array.getElem_mem hj'))]
  · intro hall q hq
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hq
    obtain ⟨-, ref, v, href, hv, hiff⟩ := hok j q hj
    have := hall ref (Array.mem_of_getElem? href)
    rw [eval_eq_evalRec (wellFormed_mem_varStore_of_evalRec_eq_some hv).1, hv] at this
    exact hiff.mpr (Option.some.inj this)

/-- The lowered rows are well formed and their wires fit 32 bits. -/
theorem lowerRows_wf [Fact p.Prime] {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows) :
    Opt.Rows.WF ⟨numVars + 1, nPub + nPrv, rows⟩ ∧ numVars + 1 < UInt32.size := by
  obtain ⟨hin, h32, -⟩ := lowerRows_ok h
  obtain ⟨-, hok⟩ := lowerRows_rowsOK h (w := fun _ ↦ 1) rfl
  refine ⟨⟨by dsimp only; omega, fun q hq ↦ ?_⟩, h32⟩
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hq
  exact (hok j q hj).1

/-- The row check finds nothing exactly when every row holds. -/
theorem firstFailingQuadratic_eq_none_iff [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {w : ℕ → ZMod p} : firstFailingQuadratic rows w = none ↔ ∀ q ∈ rows, q.Holds w := by
  unfold firstFailingQuadratic
  refine (Opt.foldIdx_induction (P := fun k (acc : Option (ℕ × ℕ × ℕ × ℕ)) ↦
      (acc = none ↔ ∀ j (hj : j < rows.size), j < k → rows[j].Holds w)) ?_ ?_).trans ?_
  · exact ⟨fun _ j _ h ↦ absurd h (Nat.not_lt_zero j), fun _ ↦ rfl⟩
  · intro i hi acc hP
    dsimp only
    split
    · rename_i hsome
      obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨nofun, fun hall ↦ nomatch hP.mpr fun j hj hji ↦ hall j hj (by omega)⟩
    · rename_i hsome
      obtain rfl : acc = none := Option.not_isSome_iff_eq_none.mp hsome
      have hprev := hP.mp rfl
      split
      · rename_i hab
        refine ⟨fun _ j hj hji ↦ ?_, fun _ ↦ rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
        · exact hprev j hj hji
        · exact beq_iff_eq.mp hab
      · rename_i hab
        exact ⟨nofun, fun hall ↦ absurd (beq_iff_eq.mpr (hall i hi (Nat.lt_succ_self i))) hab⟩
  · constructor
    · intro hall q hq
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hq
      exact hall j hj hj
    · intro hall j hj _
      exact hall _ (Array.getElem_mem hj)

theorem size_traceOfWires (w : ℕ → ZMod p) (m : ℕ) : (traceOfWires w m).size = m := by
  simp [traceOfWires]

/-- The trace of ONE then `T` is `T`. -/
theorem traceOfWires_fullWires (T : Array (ZMod p)) : traceOfWires (fullWires T) T.size = T := by
  refine Array.ext (size_traceOfWires _ _) fun i h₁ h₂ ↦ ?_
  simp [traceOfWires, fullWires]

/-- A row reads `w` only at its wires. -/
theorem holds_congr [Fact p.Prime] {q : NormalQuadratic p} {w w' : ℕ → ZMod p}
    (h : ∀ t ∈ q.A ++ q.B ++ q.C, w t.1 = w' t.1) : q.Holds w ↔ q.Holds w' := by
  unfold NormalQuadratic.Holds
  rw [evalCoeffs_congr fun t ht ↦ h t (by simp [ht]),
    evalCoeffs_congr fun t ht ↦ h t (by simp [ht]),
    evalCoeffs_congr fun t ht ↦ h t (by simp [ht])]

end Clap.SoundComplete
