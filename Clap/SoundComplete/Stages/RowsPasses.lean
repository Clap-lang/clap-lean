import Clap.SoundComplete.Stages.RowsPass
import Clap.SoundComplete.Stages.InlineRows
import Clap.SoundComplete.Stages.Compact
import Clap.SoundComplete.Stages.Duplicates
import Clap.SoundComplete.Stages.FreeRows
import Clap.SoundComplete.Stages.UnionFindSound
import Clap.SoundComplete.Stages.UnionFindComplete
import Clap.SoundComplete.Stages.UnionFindGates

/-!
# Post-lowering row pass proofs

Soundness, completeness, and composition for every pass in `Opt.runRows`.
-/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-- `w` is ONE then the honest trace on some inputs that the model accepts. -/
def Honest [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) (w : ℕ → ZMod p) :
    Prop :=
  ∃ x : Vector (ZMod p) n, [traceStore x.toArray, σ, n|circuit]ₑ.constraints ∧
    w = fullWires (honestTrace circuit σ x.toArray)

/-! ### Union-find (`Opt.UnionFind.run`) -/

/-- The witness lift of `unionFind`, evaluating each wire form. -/
def unionFindBack [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p) (rows : Opt.Rows p)
    (w : ℕ → ZMod p) (i : ℕ) : ZMod p :=
  evalCoeffs w ((Opt.UnionFind.build circuit σ rows).apply i)

/-- `unionFind` preserves well-formedness and layout invariants. -/
theorem unionFind_wf [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    {rows : Opt.Rows p} (hwf : rows.WF) (hin : rows.numInputs = n)
    (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassWF rows (Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows) := by
  subst hin
  exact ⟨Opt.UnionFind.wf hwf hw, rfl, fun _ _ ↦ rfl, fun _ h ↦ h, le_rfl,
    le_of_eq ((congrArg Array.size (Opt.mapLoop_eq _ _)).trans (Array.size_map ..))⟩

/-- `unionFind` is sound via `unionFindBack`. -/
theorem unionFind_sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    {rows : Opt.Rows p} (hwf : rows.WF) (hin : rows.numInputs = n)
    (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSound rows (Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows)
      (unionFindBack circuit (circuit.toCs σ n).σ rows) := by
  subst hin
  exact ⟨unionFind_wf hwf rfl hw, Opt.UnionFind.sound hwf hw, Opt.UnionFind.back_inputs hwf hw⟩

/-- The gate sweep keeps each form equal to its wire on honest witnesses of the circuit. -/
theorem unionFind_gateSweep [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {w : ℕ → ZMod p} (hh : Honest circuit σ n w)
    (θ : Opt.UnionFind.Subst p) (hθ : Opt.UnionFind.Fixes w θ.forms) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit (circuit.toCs σ n).σ n θ).1.forms := by
  obtain ⟨x, hx, rfl⟩ := hh
  exact Opt.UnionFind.Fixes.gateSweep (if_pos rfl)
    (fun i e ↦ ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0)
    (fun _ hi _ he ↦ nodeVal_honestTrace hr x hi he)
    (fun _ hi _ ht ↦ fullWires_honestTrace_block x hi ht)
    (fun _ hi ↦ stepConstraint_of_model hx hi) hθ

/-- `unionFind` is complete for the honest witnesses of the circuit. -/
theorem unionFind_complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {rows : Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassComplete (Honest circuit σ n) rows
      (Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows) := by
  refine ⟨unionFind_wf hwf hin hw, fun w hh hs ↦ ?_⟩
  subst hin
  exact Opt.UnionFind.complete (unionFind_gateSweep hr hh) hs

/-- `unionFind` is sound and complete for the honest witnesses of the circuit. -/
theorem unionFind_soundComplete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {rows : Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSoundComplete (Honest circuit σ n) rows
      (Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows)
      (unionFindBack circuit (circuit.toCs σ n).σ rows) :=
  { unionFind_sound hwf hin hw, unionFind_complete hr hwf hin hw with }

/-! ### Duplicates (`Opt.Duplicates.run`) -/

/-- `duplicates` preserves well-formedness and layout invariants. -/
theorem duplicates_wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassWF rows (Opt.Duplicates.run rows) :=
  ⟨Opt.Rows.select_wf hwf, rfl, fun _ _ ↦ rfl, fun _ h ↦ h, le_rfl,
    Opt.Duplicates.rows_size_le rows⟩

/-- `duplicates` is sound with the identity witness lift. -/
theorem duplicates_sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Opt.Duplicates.run rows) id :=
  ⟨duplicates_wf hwf, Opt.Duplicates.sound, fun _ _ _ ↦ rfl⟩

/-- `duplicates` is complete for every witness. -/
theorem duplicates_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Opt.Duplicates.run rows) :=
  ⟨duplicates_wf hwf, fun w _ ↦ Opt.Duplicates.complete w⟩

/-- `duplicates` is sound and complete for every witness. -/
theorem duplicates_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Opt.Duplicates.run rows) id :=
  { duplicates_sound hwf, duplicates_complete hwf with }

/-! ### Free rows (`Opt.FreeRows.run`) -/

/-- `freeRows` preserves well-formedness and layout invariants. -/
theorem freeRows_wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassWF rows (Opt.FreeRows.run rows) :=
  ⟨Opt.Rows.select_wf hwf, rfl, fun _ _ ↦ rfl, fun _ h ↦ h, le_rfl,
    Opt.FreeRows.rows_size_le hwf⟩

/-- `freeRows` is sound via `Opt.FreeRows.extend`. -/
theorem freeRows_sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Opt.FreeRows.run rows) (Opt.FreeRows.extend rows) :=
  ⟨freeRows_wf hwf, Opt.FreeRows.sound hwf, Opt.FreeRows.back_inputs hwf⟩

/-- `freeRows` is complete for every witness. -/
theorem freeRows_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Opt.FreeRows.run rows) :=
  ⟨freeRows_wf hwf, fun w _ ↦ Opt.FreeRows.complete w⟩

/-- `freeRows` is sound and complete for every witness. -/
theorem freeRows_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Opt.FreeRows.run rows) (Opt.FreeRows.extend rows) :=
  { freeRows_sound hwf, freeRows_complete hwf with }

/-! ### Compaction (`Opt.Compact.run`) -/

/-- `compact` preserves well-formedness and layout invariants. -/
theorem compact_wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassWF rows (Opt.Compact.run rows) :=
  ⟨Opt.Compact.wf hwf, rfl, Opt.Compact.wire_inputs hwf.1, Opt.Compact.wire_lt,
    Opt.Compact.numWires_le rows, Opt.Compact.rows_size_le rows⟩

/-- `compact` is sound via `Opt.Compact.embed`. -/
theorem compact_sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Opt.Compact.run rows) (Opt.Compact.embed rows) :=
  ⟨compact_wf hwf, Opt.Compact.sound hwf, Opt.Compact.back_inputs hwf.1⟩

/-- `compact` is complete for every witness. -/
theorem compact_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Opt.Compact.run rows) :=
  ⟨compact_wf hwf, fun w _ ↦ Opt.Compact.complete hwf w⟩

/-- `compact` is sound and complete for every witness. -/
theorem compact_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Opt.Compact.run rows) (Opt.Compact.embed rows) :=
  { compact_sound hwf, compact_complete hwf with }

/-! ### Composed post-lowering pipeline (`Opt.runRows`) -/

/-- One conditional step of `Opt.runRows`. -/
def rowsStep (on : Bool) (pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin)
    (acc : Opt.Rows p × Opt.RowsOrigin) : Opt.Rows p × Opt.RowsOrigin :=
  if on then
    let (rows, before) := acc
    let (rows, origin) := pass rows
    (rows, before.andThen origin)
  else acc

/-- Composed witness lift for one conditional step of `Opt.runRows`. -/
def rowsStepBack (on : Bool) (back : Opt.Rows p → (ℕ → ZMod p) → ℕ → ZMod p)
    (cur : Opt.Rows p) (prevBack : (ℕ → ZMod p) → ℕ → ZMod p) : (ℕ → ZMod p) → ℕ → ZMod p :=
  if on then fun w ↦ prevBack (back cur w) else prevBack

/-- Composed witness lift across all enabled passes in `Opt.runRows`. -/
def runRowsBack [Fact p.Prime] (passes : Opt.Passes) (circuit : Circuit) (σ : HashConsSt p)
    (rows : Opt.Rows p) : (ℕ → ZMod p) → ℕ → ZMod p :=
  let s₀ := (rows, Opt.RowsOrigin.id)
  let b₀ : (ℕ → ZMod p) → ℕ → ZMod p := id
  let s₁ := rowsStep passes.unionFind (Opt.UnionFind.run circuit σ) s₀
  let b₁ := rowsStepBack passes.unionFind (unionFindBack circuit σ) s₀.1 b₀
  let s₂ := rowsStep passes.inline Opt.Inline.runRows s₁
  let b₂ := rowsStepBack passes.inline Opt.Inline.back s₁.1 b₁
  let s₃ := rowsStep passes.duplicates Opt.Duplicates.run s₂
  let b₃ := rowsStepBack passes.duplicates (fun _ ↦ id) s₂.1 b₂
  let s₄ := rowsStep passes.freeRows Opt.FreeRows.run s₃
  let b₄ := rowsStepBack passes.freeRows Opt.FreeRows.extend s₃.1 b₃
  rowsStepBack passes.compact Opt.Compact.embed s₄.1 b₄

/-- `Opt.runRows` unfolds to its five conditional pass steps in order. -/
theorem runRows_eq [Fact p.Prime] (passes : Opt.Passes) (circuit : Circuit) (σ : HashConsSt p)
    (rows : Opt.Rows p) :
    Opt.runRows passes circuit σ rows =
      rowsStep passes.compact Opt.Compact.run (rowsStep passes.freeRows Opt.FreeRows.run
        (rowsStep passes.duplicates Opt.Duplicates.run
          (rowsStep passes.inline Opt.Inline.runRows
            (rowsStep passes.unionFind (Opt.UnionFind.run circuit σ) (rows, .id))))) :=
  rfl

/-- One conditional step preserves soundness. -/
theorem RowsPassSound.rowsStep [Fact p.Prime] {rows : Opt.Rows p}
    {acc : Opt.Rows p × Opt.RowsOrigin} {on : Bool}
    {pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin}
    {back : Opt.Rows p → (ℕ → ZMod p) → ℕ → ZMod p}
    {prevBack : (ℕ → ZMod p) → ℕ → ZMod p}
    (h : RowsPassSound rows acc prevBack)
    (hp : on = true → RowsPassSound acc.1 (pass acc.1) (back acc.1)) :
    RowsPassSound rows (rowsStep on pass acc) (rowsStepBack on back acc.1 prevBack) := by
  obtain ⟨r, o⟩ := acc
  cases on with
  | false => exact h
  | true => exact h.trans (hp rfl)

/-- One conditional step preserves completeness. -/
theorem RowsPassComplete.rowsStep [Fact p.Prime] {good good' : (ℕ → ZMod p) → Prop}
    {rows : Opt.Rows p} {acc : Opt.Rows p × Opt.RowsOrigin} {on : Bool}
    {pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin}
    (h : RowsPassComplete good rows acc)
    (hp : on = true → RowsPassComplete good' acc.1 (pass acc.1))
    (hg : ∀ w, good w → good' (w ∘ acc.2.wire)) :
    RowsPassComplete good rows (rowsStep on pass acc) := by
  obtain ⟨r, o⟩ := acc
  cases on with
  | false => exact h
  | true => exact h.trans (hp rfl) hg

/-- `Opt.runRows` is sound via `runRowsBack`. -/
theorem runRows_sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (passes : Opt.Passes) {rows : Opt.Rows p} (hwf : rows.WF) (hin : rows.numInputs = n)
    (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSound rows (Opt.runRows passes circuit (circuit.toCs σ n).σ rows)
      (runRowsBack passes circuit (circuit.toCs σ n).σ rows) := by
  rw [runRows_eq]
  unfold runRowsBack
  dsimp only
  have h₀ := RowsPassSound.refl hwf
  have h₁ := h₀.rowsStep (on := passes.unionFind) (back := unionFindBack circuit (circuit.toCs σ n).σ)
    fun _ ↦ unionFind_sound (σ := σ) hwf hin hw
  have h₂ := h₁.rowsStep (on := passes.inline) (back := Opt.Inline.back)
    fun _ ↦ inlineRows_sound h₁.wf
  have h₃ := h₂.rowsStep (on := passes.duplicates) (back := fun _ ↦ id)
    fun _ ↦ duplicates_sound h₂.wf
  have h₄ := h₃.rowsStep (on := passes.freeRows) (back := Opt.FreeRows.extend)
    fun _ ↦ freeRows_sound h₃.wf
  exact h₄.rowsStep (on := passes.compact) (back := Opt.Compact.embed)
    fun _ ↦ compact_sound h₄.wf

/-- `Opt.runRows` is complete for honest witnesses of the circuit. -/
theorem runRows_complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (passes : Opt.Passes) {rows : Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassComplete (Honest circuit σ n) rows
      (Opt.runRows passes circuit (circuit.toCs σ n).σ rows) := by
  rw [runRows_eq]
  have h₀ : RowsPassComplete (Honest circuit σ n) rows (rows, .id) := RowsPassComplete.refl hwf
  have h₁ := h₀.rowsStep (on := passes.unionFind) (fun _ ↦ unionFind_complete hr hwf hin hw)
    fun _ hw' ↦ hw'
  have h₂ := h₁.rowsStep (on := passes.inline) (fun _ ↦ inlineRows_complete h₁.wf)
    fun _ _ ↦ trivial
  have h₃ := h₂.rowsStep (on := passes.duplicates) (fun _ ↦ duplicates_complete h₂.wf)
    fun _ _ ↦ trivial
  have h₄ := h₃.rowsStep (on := passes.freeRows) (fun _ ↦ freeRows_complete h₃.wf)
    fun _ _ ↦ trivial
  exact h₄.rowsStep (on := passes.compact) (fun _ ↦ compact_complete h₄.wf) fun _ _ ↦ trivial

/-- `Opt.runRows` is both sound and complete for honest witnesses of the circuit. -/
theorem runRows_soundComplete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (passes : Opt.Passes) {rows : Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSoundComplete (Honest circuit σ n) rows
      (Opt.runRows passes circuit (circuit.toCs σ n).σ rows)
      (runRowsBack passes circuit (circuit.toCs σ n).σ rows) :=
  { runRows_sound passes hwf hin hw, runRows_complete hr passes hwf hin hw with }

end Clap.SoundComplete
