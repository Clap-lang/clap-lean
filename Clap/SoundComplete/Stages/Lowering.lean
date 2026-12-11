import Clap.SoundComplete.Stages.Cfold
import Clap.SoundComplete.Stages.LoweringShapes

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

/-- Wire ids strictly increasing and below `n`, and no zero coefficient. -/
def CanonicalOver [Fact p.Prime] (n : ℕ) (a : Coefficients p) : Prop :=
  SortedCoeffs a ∧ ∀ t ∈ a, t.1 < n ∧ t.2 ≠ 0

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

/-- The trace that wires `1 … numVars` hold. -/
def traceOfWires (w : ℕ → ZMod p) (numVars : ℕ) : Array (ZMod p) :=
  Array.ofFn fun i : Fin numVars ↦ w (i + 1)

/-- The lowered rows hold under `w` exactly when ONE is 1 and the system holds on the trace of
`w`. -/
theorem lowerRows_sat [Fact p.Prime] {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows)
    (w : ℕ → ZMod p) :
    Opt.Rows.Sat ⟨numVars + 1, nPub + nPrv, rows⟩ w ↔
      w 0 = 1 ∧ cs.Sat (traceOfWires w numVars) := by
  obtain ⟨-, -, -, -, st, hlow, hs, rfl⟩ := lowerRows_ok h
  unfold Opt.Rows.Sat ConstraintSystem.Sat
  refine and_congr_right fun hρ ↦ ?_
  have hΓ : ∀ i < numVars, (traceStore (traceOfWires w numVars))[i]? = some (w (i + 1)) := by
    intro i hi
    rw [getElem?_traceStore]
    simp only [traceOfWires, Array.size_ofFn, hi, getElem?_pos, Array.getElem_ofFn]
  obtain ⟨hsize, hok⟩ := lowerAssertions_ok numVars hρ hΓ cs.eq0s 0 {} st hlow hs clean_empty
    (fun ref f h ↦ by simp at h) rfl (fun j row h ↦ by simp at h) (Nat.zero_le _)
  constructor
  · intro hall e he
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp he
    have hj' : j < st.rows.size := by
      have := (Array.getElem?_eq_some_iff.mp hj).1
      omega
    obtain ⟨ref, v, href, hv, hiff⟩ := hok j st.rows[j] (Array.getElem?_eq_getElem hj')
    rw [hj, Option.some.injEq] at href
    subst href
    rw [eval_eq_evalRec (wellFormed_mem_varStore_of_evalRec_eq_some hv).1, hv,
      hiff.mp (hall _ (Array.getElem_mem hj'))]
  · intro hall q hq
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hq
    obtain ⟨ref, v, href, hv, hiff⟩ := hok j q hj
    have := hall ref (Array.mem_of_getElem? href)
    rw [eval_eq_evalRec (wellFormed_mem_varStore_of_evalRec_eq_some hv).1, hv] at this
    exact hiff.mpr (Option.some.inj this)

/-- The lowered rows are well formed and their wires fit 32 bits. -/
theorem lowerRows_wf [Fact p.Prime] {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows) :
    Opt.Rows.WF ⟨numVars + 1, nPub + nPrv, rows⟩ ∧ numVars + 1 < UInt32.size := by
  obtain ⟨hin, h32, -, -, st, hlow, hs, rfl⟩ := lowerRows_ok h
  have hshaped := lowerAssertions_shaped numVars cs.eq0s 0 {} st hlow hs clean_empty
    (fun ref f h ↦ by simp at h) (fun j row h ↦ by simp at h)
  have hcan : ∀ a : Coefficients p, ShapedCoeffs numVars a → CanonicalOver (numVars + 1) a :=
    fun a ha ↦ ⟨ha.1, fun t ht ↦ ⟨Nat.lt_succ_of_le (ha.2 t ht).2, (ha.2 t ht).1⟩⟩
  refine ⟨⟨by dsimp only; omega, fun q hq ↦ ?_⟩, h32⟩
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hq
  obtain ⟨hA, hB, hC⟩ := hshaped j q hj
  exact ⟨hcan _ hA, hcan _ hB, hcan _ hC⟩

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

theorem evalCoeffs_congr [Fact p.Prime] {w w' : ℕ → ZMod p} {a : Coefficients p}
    (h : ∀ t ∈ a, w t.1 = w' t.1) : evalCoeffs w a = evalCoeffs w' a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    obtain ⟨i, v⟩ := t
    simp only [evalCoeffs]
    rw [h (i, v) List.mem_cons_self, ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)]

/-- A row reads `w` only at its wires. -/
theorem holds_congr [Fact p.Prime] {q : NormalQuadratic p} {w w' : ℕ → ZMod p}
    (h : ∀ t ∈ q.A ++ q.B ++ q.C, w t.1 = w' t.1) : q.Holds w ↔ q.Holds w' := by
  unfold NormalQuadratic.Holds
  rw [evalCoeffs_congr fun t ht ↦ h t (by simp [ht]),
    evalCoeffs_congr fun t ht ↦ h t (by simp [ht]),
    evalCoeffs_congr fun t ht ↦ h t (by simp [ht])]

end Clap.SoundComplete
