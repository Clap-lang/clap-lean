import Clap.SoundComplete.Stages.Cfold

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
  sorry

/-- The lowered rows are well formed and their wires fit 32 bits. -/
theorem lowerRows_wf [Fact p.Prime] {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows) :
    Opt.Rows.WF ⟨numVars + 1, nPub + nPrv, rows⟩ ∧ numVars + 1 < UInt32.size := by
  sorry

/-- The row check finds nothing exactly when every row holds. -/
theorem firstFailingQuadratic_eq_none_iff [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {w : ℕ → ZMod p} : firstFailingQuadratic rows w = none ↔ ∀ q ∈ rows, q.Holds w := by
  sorry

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
