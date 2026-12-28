import Clap.SoundComplete.Stages.RowsPass
import Clap.SoundComplete.Stages.Cfold
import Clap.SoundComplete.Stages.RowsPasses

/-!
# Soundness and completeness of all optimization passes

Collects uniform soundness, completeness, and combined theorems for every pre-lowering and post-lowering pass in pipeline order.
-/

namespace Clap.SoundComplete.Opt

open ConstraintSystem

variable {p : ℕ}

/-! ## Pre-lowering passes (`Opt.runCs`) -/

/-- Constant folding is sound on traces covering input variables. -/
theorem cfold_sound [Fact p.Prime] (cs : ConstraintSystem p) :
    CsPassSound cs (Clap.Opt.Cfold.run cs).1 :=
  fun h ↦ Clap.SoundComplete.cfold_sound h

/-- Constant folding is complete on traces covering input variables. -/
theorem cfold_complete [Fact p.Prime] (cs : ConstraintSystem p) :
    CsPassComplete cs (Clap.Opt.Cfold.run cs).1 :=
  fun h ↦ Clap.SoundComplete.cfold_complete h

/-- Constant folding is sound and complete on traces covering input variables. -/
theorem cfold_soundComplete [Fact p.Prime] (cs : ConstraintSystem p) :
    CsPassSoundComplete cs (Clap.Opt.Cfold.run cs).1 :=
  fun h ↦ Clap.SoundComplete.cfold_sat h

/-- Pre-lowering `inline` is sound on traces covering input variables. -/
theorem inlineCs_sound [Fact p.Prime] (cs : ConstraintSystem p) :
    CsPassSound cs (Clap.Opt.Inline.runCs cs).1 :=
  fun h ↦ Clap.SoundComplete.inlineCs_sound h

/-- Pre-lowering `inline` is complete on traces covering input variables. -/
theorem inlineCs_complete [Fact p.Prime] (cs : ConstraintSystem p) :
    CsPassComplete cs (Clap.Opt.Inline.runCs cs).1 :=
  fun h ↦ Clap.SoundComplete.inlineCs_complete h

/-- Pre-lowering `inline` is sound and complete on traces covering input variables. -/
theorem inlineCs_soundComplete [Fact p.Prime] (cs : ConstraintSystem p) :
    CsPassSoundComplete cs (Clap.Opt.Inline.runCs cs).1 :=
  fun h ↦ Clap.SoundComplete.inlineCs_sat h

/-- All enabled pre-lowering passes are sound on traces covering input variables. -/
theorem runCs_sound [Fact p.Prime] (passes : Clap.Opt.Passes) (cs : ConstraintSystem p) :
    CsPassSound cs (Clap.Opt.runCs passes cs).1 :=
  fun h ↦ Clap.SoundComplete.runCs_sound passes h

/-- All enabled pre-lowering passes are complete on traces covering input variables. -/
theorem runCs_complete [Fact p.Prime] (passes : Clap.Opt.Passes) (cs : ConstraintSystem p) :
    CsPassComplete cs (Clap.Opt.runCs passes cs).1 :=
  fun h ↦ Clap.SoundComplete.runCs_complete passes h

/-- All enabled pre-lowering passes are sound and complete on traces covering input variables. -/
theorem runCs_soundComplete [Fact p.Prime] (passes : Clap.Opt.Passes) (cs : ConstraintSystem p) :
    CsPassSoundComplete cs (Clap.Opt.runCs passes cs).1 :=
  fun h ↦ Clap.SoundComplete.runCs_sat passes h

/-! ## Post-lowering passes (`Opt.runRows`) -/

/-- `unionFind` is sound via `unionFindBack`. -/
theorem unionFind_sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    {rows : Clap.Opt.Rows p} (hwf : rows.WF) (hin : rows.numInputs = n)
    (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSound rows (Clap.Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows)
      (unionFindBack circuit (circuit.toCs σ n).σ rows) :=
  Clap.SoundComplete.unionFind_sound hwf hin hw

/-- `unionFind` is complete for honest witnesses of the circuit. -/
theorem unionFind_complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {rows : Clap.Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassComplete (Honest circuit σ n) rows
      (Clap.Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows) :=
  Clap.SoundComplete.unionFind_complete hr hwf hin hw

/-- `unionFind` is sound and complete for honest witnesses of the circuit. -/
theorem unionFind_soundComplete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {rows : Clap.Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSoundComplete (Honest circuit σ n) rows
      (Clap.Opt.UnionFind.run circuit (circuit.toCs σ n).σ rows)
      (unionFindBack circuit (circuit.toCs σ n).σ rows) :=
  Clap.SoundComplete.unionFind_soundComplete hr hwf hin hw

/-- Post-lowering `inline` is sound via `Opt.Inline.back`. -/
theorem inlineRows_sound [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Clap.Opt.Inline.runRows rows) (Clap.Opt.Inline.back rows) :=
  Clap.SoundComplete.inlineRows_sound hwf

/-- Post-lowering `inline` is complete for every witness. -/
theorem inlineRows_complete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Clap.Opt.Inline.runRows rows) :=
  Clap.SoundComplete.inlineRows_complete hwf

/-- Post-lowering `inline` is sound and complete for every witness. -/
theorem inlineRows_soundComplete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Clap.Opt.Inline.runRows rows) (Clap.Opt.Inline.back rows) :=
  Clap.SoundComplete.inlineRows_soundComplete hwf

/-- `duplicates` is sound with the identity witness lift. -/
theorem duplicates_sound [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Clap.Opt.Duplicates.run rows) id :=
  Clap.SoundComplete.duplicates_sound hwf

/-- `duplicates` is complete for every witness. -/
theorem duplicates_complete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Clap.Opt.Duplicates.run rows) :=
  Clap.SoundComplete.duplicates_complete hwf

/-- `duplicates` is sound and complete for every witness. -/
theorem duplicates_soundComplete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Clap.Opt.Duplicates.run rows) id :=
  Clap.SoundComplete.duplicates_soundComplete hwf

/-- `freeRows` is sound via `Opt.FreeRows.extend`. -/
theorem freeRows_sound [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Clap.Opt.FreeRows.run rows) (Clap.Opt.FreeRows.extend rows) :=
  Clap.SoundComplete.freeRows_sound hwf

/-- `freeRows` is complete for every witness. -/
theorem freeRows_complete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Clap.Opt.FreeRows.run rows) :=
  Clap.SoundComplete.freeRows_complete hwf

/-- `freeRows` is sound and complete for every witness. -/
theorem freeRows_soundComplete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Clap.Opt.FreeRows.run rows) (Clap.Opt.FreeRows.extend rows) :=
  Clap.SoundComplete.freeRows_soundComplete hwf

/-- `compact` is sound via `Opt.Compact.embed`. -/
theorem compact_sound [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Clap.Opt.Compact.run rows) (Clap.Opt.Compact.embed rows) :=
  Clap.SoundComplete.compact_sound hwf

/-- `compact` is complete for every witness. -/
theorem compact_complete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Clap.Opt.Compact.run rows) :=
  Clap.SoundComplete.compact_complete hwf

/-- `compact` is sound and complete for every witness. -/
theorem compact_soundComplete [Fact p.Prime] {rows : Clap.Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Clap.Opt.Compact.run rows) (Clap.Opt.Compact.embed rows) :=
  Clap.SoundComplete.compact_soundComplete hwf

/-- All enabled post-lowering passes are sound via `runRowsBack`. -/
theorem runRows_sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (passes : Clap.Opt.Passes) {rows : Clap.Opt.Rows p} (hwf : rows.WF) (hin : rows.numInputs = n)
    (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSound rows (Clap.Opt.runRows passes circuit (circuit.toCs σ n).σ rows)
      (runRowsBack passes circuit (circuit.toCs σ n).σ rows) :=
  Clap.SoundComplete.runRows_sound passes hwf hin hw

/-- All enabled post-lowering passes are complete for honest witnesses of the circuit. -/
theorem runRows_complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (passes : Clap.Opt.Passes) {rows : Clap.Opt.Rows p}
    (hwf : rows.WF) (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassComplete (Honest circuit σ n) rows
      (Clap.Opt.runRows passes circuit (circuit.toCs σ n).σ rows) :=
  Clap.SoundComplete.runRows_complete hr passes hwf hin hw

/-- All enabled post-lowering passes are sound and complete for honest witnesses of the circuit. -/
theorem runRows_soundComplete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (passes : Clap.Opt.Passes) {rows : Clap.Opt.Rows p}
    (hwf : rows.WF) (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPassSoundComplete (Honest circuit σ n) rows
      (Clap.Opt.runRows passes circuit (circuit.toCs σ n).σ rows)
      (runRowsBack passes circuit (circuit.toCs σ n).σ rows) :=
  Clap.SoundComplete.runRows_soundComplete hr passes hwf hin hw

end Clap.SoundComplete.Opt
