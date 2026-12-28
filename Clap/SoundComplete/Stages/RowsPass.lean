import Clap.SoundComplete.Stages.Lowering

/-!
# Optimization pass proof contracts

Shared soundness, completeness, and well-formedness contracts for constraint-system and row passes.
-/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Constraint-system pass contracts -/

/-- Soundness of a constraint-system transformation on traces covering input variables. -/
def CsPassSound [Fact p.Prime] (cs cs' : ConstraintSystem p) : Prop :=
  ∀ {T : Array (ZMod p)}, cs.VarsBelow T.size → cs'.Sat T → cs.Sat T

/-- Completeness of a constraint-system transformation on traces covering input variables. -/
def CsPassComplete [Fact p.Prime] (cs cs' : ConstraintSystem p) : Prop :=
  ∀ {T : Array (ZMod p)}, cs.VarsBelow T.size → cs.Sat T → cs'.Sat T

/-- Bidirectional soundness and completeness of a constraint-system transformation. -/
def CsPassSoundComplete [Fact p.Prime] (cs cs' : ConstraintSystem p) : Prop :=
  ∀ {T : Array (ZMod p)}, cs.VarsBelow T.size → (cs'.Sat T ↔ cs.Sat T)

/-- Extract soundness from bidirectional constraint-system equivalence. -/
theorem CsPassSoundComplete.sound [Fact p.Prime] {cs cs' : ConstraintSystem p}
    (h : CsPassSoundComplete cs cs') : CsPassSound cs cs' :=
  fun hvb hs ↦ (h hvb).mp hs

/-- Extract completeness from bidirectional constraint-system equivalence. -/
theorem CsPassSoundComplete.complete [Fact p.Prime] {cs cs' : ConstraintSystem p}
    (h : CsPassSoundComplete cs cs') : CsPassComplete cs cs' :=
  fun hvb hs ↦ (h hvb).mpr hs

/-! ### Row pass contracts -/

/-- Layout, wire-origin, and well-formedness invariants preserved from `rows` to `out`. -/
structure RowsPassWF [Fact p.Prime] (rows : Opt.Rows p) (out : Opt.Rows p × Opt.RowsOrigin) : Prop where
  /-- The output rows are well formed. -/
  wf : out.1.WF
  /-- The pass keeps the number of inputs. -/
  numInputs : out.1.numInputs = rows.numInputs
  /-- The wire map keeps ONE and the inputs. -/
  wire_inputs : ∀ j ≤ rows.numInputs, out.2.wire j = j
  /-- Each output wire comes from an input wire. -/
  wire_lt : ∀ j < out.1.numWires, out.2.wire j < rows.numWires
  /-- The pass adds no wire. -/
  numWires_le : out.1.numWires ≤ rows.numWires
  /-- The pass adds no row. -/
  rows_size_le : out.1.rows.size ≤ rows.rows.size

/-- Soundness of `out` with respect to `rows` through witness reconstruction `back`. -/
structure RowsPassSound [Fact p.Prime] (rows : Opt.Rows p)
    (out : Opt.Rows p × Opt.RowsOrigin) (back : (ℕ → ZMod p) → ℕ → ZMod p) : Prop
    extends RowsPassWF rows out where
  /-- A witness of the output lifts to a witness of the input via `back`. -/
  sound : ∀ w, out.1.Sat w → rows.Sat (back w)
  /-- The witness lift keeps ONE and the inputs. -/
  back_inputs : ∀ w, ∀ i ≤ rows.numInputs, back w i = w i

/-- Completeness of `out` with respect to `rows` on `good` witnesses via `out.2.wire`. -/
structure RowsPassComplete [Fact p.Prime] (good : (ℕ → ZMod p) → Prop)
    (rows : Opt.Rows p) (out : Opt.Rows p × Opt.RowsOrigin) : Prop
    extends RowsPassWF rows out where
  /-- A good witness of the input gives a witness of the output through the wire map. -/
  complete : ∀ w, good w → rows.Sat w → out.1.Sat (w ∘ out.2.wire)

/-- Combined soundness and completeness of `out` with respect to `rows`. -/
structure RowsPassSoundComplete [Fact p.Prime] (good : (ℕ → ZMod p) → Prop)
    (rows : Opt.Rows p) (out : Opt.Rows p × Opt.RowsOrigin)
    (back : (ℕ → ZMod p) → ℕ → ZMod p) : Prop
    extends RowsPassSound rows out back, RowsPassComplete good rows out

/-- Unconditional soundness and completeness for every witness. -/
abbrev RowsPassEquiv [Fact p.Prime] (rows : Opt.Rows p)
    (out : Opt.Rows p × Opt.RowsOrigin) (back : (ℕ → ZMod p) → ℕ → ZMod p) : Prop :=
  RowsPassSoundComplete (fun _ ↦ True) rows out back

/-! ### Reflexivity and composition -/

/-- Identity transformation preserves well-formedness and layout. -/
theorem RowsPassWF.refl [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassWF rows (rows, .id) where
  wf := hwf
  numInputs := rfl
  wire_inputs := fun _ _ ↦ rfl
  wire_lt := fun _ h ↦ h
  numWires_le := le_rfl
  rows_size_le := le_rfl

/-- Composing two well-formed transformations preserves well-formedness and layout. -/
theorem RowsPassWF.trans [Fact p.Prime] {rows : Opt.Rows p} {mid next : Opt.Rows p × Opt.RowsOrigin}
    (h₁ : RowsPassWF rows mid) (h₂ : RowsPassWF mid.1 next) :
    RowsPassWF rows (next.1, mid.2.andThen next.2) where
  wf := h₂.wf
  numInputs := h₂.numInputs.trans h₁.numInputs
  wire_inputs := fun j hj ↦ by
    show mid.2.wire (next.2.wire j) = j
    rw [h₂.wire_inputs j (by rw [h₁.numInputs]; exact hj), h₁.wire_inputs j hj]
  wire_lt := fun j hj ↦ h₁.wire_lt _ (h₂.wire_lt j hj)
  numWires_le := h₂.numWires_le.trans h₁.numWires_le
  rows_size_le := h₂.rows_size_le.trans h₁.rows_size_le

/-- Identity transformation is sound via `id`. -/
theorem RowsPassSound.refl [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (rows, .id) id where
  toRowsPassWF := RowsPassWF.refl hwf
  sound := fun _ h ↦ h
  back_inputs := fun _ _ _ ↦ rfl

/-- Composing two sound transformations yields a sound transformation. -/
theorem RowsPassSound.trans [Fact p.Prime] {rows : Opt.Rows p}
    {mid next : Opt.Rows p × Opt.RowsOrigin}
    {back₁ back₂ : (ℕ → ZMod p) → ℕ → ZMod p}
    (h₁ : RowsPassSound rows mid back₁) (h₂ : RowsPassSound mid.1 next back₂) :
    RowsPassSound rows (next.1, mid.2.andThen next.2) (fun w ↦ back₁ (back₂ w)) where
  toRowsPassWF := h₁.toRowsPassWF.trans h₂.toRowsPassWF
  sound := fun w hw ↦ h₁.sound _ (h₂.sound w hw)
  back_inputs := fun w i hi ↦ by
    rw [h₁.back_inputs _ i hi, h₂.back_inputs w i (by rw [h₁.numInputs]; exact hi)]

/-- Identity transformation is complete for any witness predicate. -/
theorem RowsPassComplete.refl [Fact p.Prime] {good : (ℕ → ZMod p) → Prop}
    {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete good rows (rows, .id) where
  toRowsPassWF := RowsPassWF.refl hwf
  complete := fun _ _ h ↦ h

/-- Composing two complete transformations yields a complete transformation. -/
theorem RowsPassComplete.trans [Fact p.Prime] {good good' : (ℕ → ZMod p) → Prop}
    {rows : Opt.Rows p} {mid next : Opt.Rows p × Opt.RowsOrigin}
    (h₁ : RowsPassComplete good rows mid) (h₂ : RowsPassComplete good' mid.1 next)
    (hg : ∀ w, good w → good' (w ∘ mid.2.wire)) :
    RowsPassComplete good rows (next.1, mid.2.andThen next.2) where
  toRowsPassWF := h₁.toRowsPassWF.trans h₂.toRowsPassWF
  complete := fun w hw hs ↦ h₂.complete (w ∘ mid.2.wire) (hg w hw) (h₁.complete w hw hs)

/-- Identity transformation is sound and complete. -/
theorem RowsPassSoundComplete.refl [Fact p.Prime] {good : (ℕ → ZMod p) → Prop}
    {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassSoundComplete good rows (rows, .id) id :=
  { RowsPassSound.refl hwf, RowsPassComplete.refl hwf with }

/-- Composing two sound and complete transformations yields a sound and complete transformation. -/
theorem RowsPassSoundComplete.trans [Fact p.Prime] {good good' : (ℕ → ZMod p) → Prop}
    {rows : Opt.Rows p} {mid next : Opt.Rows p × Opt.RowsOrigin}
    {back₁ back₂ : (ℕ → ZMod p) → ℕ → ZMod p}
    (h₁ : RowsPassSoundComplete good rows mid back₁)
    (h₂ : RowsPassSoundComplete good' mid.1 next back₂)
    (hg : ∀ w, good w → good' (w ∘ mid.2.wire)) :
    RowsPassSoundComplete good rows (next.1, mid.2.andThen next.2) (fun w ↦ back₁ (back₂ w)) :=
  { h₁.toRowsPassSound.trans h₂.toRowsPassSound,
    h₁.toRowsPassComplete.trans h₂.toRowsPassComplete hg with }

end Clap.SoundComplete
