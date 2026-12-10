import Clap.SoundComplete.Stages.Lowering
import Clap.SoundComplete.Stages.Compact
import Clap.SoundComplete.Stages.Duplicates
import Clap.SoundComplete.Stages.FreeRows

/-! S6, the rows passes. Each pass is a record with a back map for soundness and the wire map for
completeness, and the records compose along `runRows`. -/

namespace Clap.SoundComplete

open ConstraintSystem

universe u

variable {p : ℕ}

/-- `w` is ONE then the honest trace on some inputs. -/
def Honest [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) (w : ℕ → ZMod p) :
    Prop :=
  ∃ x : Vector (ZMod p) n, w = fullWires (honestTrace circuit σ x.toArray)

/-- `pass` on `rows` is sound through `back`, complete for the `good` witnesses, keeps the inputs
and gives well formed rows. -/
structure RowsPass [Fact p.Prime] (good : (ℕ → ZMod p) → Prop)
    (pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin)
    (back : Opt.Rows p → (ℕ → ZMod p) → ℕ → ZMod p) (rows : Opt.Rows p) : Prop where
  /-- A witness of the output gives one of the input through the back map. -/
  sound : ∀ w, (pass rows).1.Sat w → rows.Sat (back rows w)
  /-- A good witness of the input gives one of the output through the wire map. -/
  complete : ∀ w, good w → rows.Sat w → (pass rows).1.Sat (w ∘ (pass rows).2.wire)
  /-- The back map keeps ONE and the inputs. -/
  back_inputs : ∀ w, ∀ i ≤ rows.numInputs, back rows w i = w i
  /-- The pass keeps the number of inputs. -/
  numInputs : (pass rows).1.numInputs = rows.numInputs
  /-- The wire map keeps ONE and the inputs. -/
  wire_inputs : ∀ j ≤ rows.numInputs, (pass rows).2.wire j = j
  /-- Each output wire comes from an input wire. -/
  wire_lt : ∀ j < (pass rows).1.numWires, (pass rows).2.wire j < rows.numWires
  /-- The output is well formed. -/
  wf : (pass rows).1.WF

/-- The back map of `unionFind`, each wire the value of its form. -/
def unionFindBack [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p) (rows : Opt.Rows p)
    (w : ℕ → ZMod p) (i : ℕ) : ZMod p :=
  evalCoeffs w ((Opt.UnionFind.build circuit σ rows).apply i)

/-- `unionFind` on the heap of `toCs` is a rows pass for the honest witnesses of the circuit. -/
theorem unionFind_pass [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {rows : Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    RowsPass (Honest circuit σ n) (Opt.UnionFind.run circuit (circuit.toCs σ n).σ)
      (unionFindBack circuit (circuit.toCs σ n).σ) rows := by
  sorry

/-- `duplicates` is a rows pass for every witness, with the identity as its back map. -/
theorem duplicates_pass [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPass (fun _ ↦ True) Opt.Duplicates.run (fun _ w ↦ w) rows := by
  exact ⟨Opt.Duplicates.sound, fun w _ ↦ Opt.Duplicates.complete w, fun _ _ _ ↦ rfl, rfl,
    fun _ _ ↦ rfl, fun _ h ↦ h, Opt.Duplicates.wf hwf⟩

/-- `freeRows` is a rows pass for every witness, with `extend` as its back map. -/
theorem freeRows_pass [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPass (fun _ ↦ True) Opt.FreeRows.run Opt.FreeRows.extend rows := by
  exact ⟨Opt.FreeRows.sound hwf, fun w _ ↦ Opt.FreeRows.complete w, Opt.FreeRows.back_inputs hwf,
    rfl, fun _ _ ↦ rfl, fun _ h ↦ h, Opt.FreeRows.wf hwf⟩

/-- `compact` is a rows pass for every witness, with `embed` as its back map. -/
theorem compact_pass [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPass (fun _ ↦ True) Opt.Compact.run Opt.Compact.embed rows := by
  exact ⟨Opt.Compact.sound hwf, fun w _ ↦ Opt.Compact.complete hwf w,
    Opt.Compact.back_inputs hwf.1, rfl, Opt.Compact.wire_inputs hwf.1, Opt.Compact.wire_lt,
    Opt.Compact.wf hwf⟩

/-- `foldRange` is a fold over `lo, …, hi - 1`. -/
theorem _root_.Clap.Opt.foldRange_eq {β : Type u} (lo hi : ℕ) (init : β) (f : β → ℕ → β) :
    Opt.foldRange lo hi init f = (List.range' lo (hi - lo)).foldl f init := by
  have key : ∀ n i acc, hi - i = n →
      Opt.foldRange.go hi f i acc = (List.range' i (hi - i)).foldl f acc := by
    intro n
    induction n with
    | zero =>
      intro i acc hn
      rw [Opt.foldRange.go, if_neg (by omega), hn]
      rfl
    | succ n ih =>
      intro i acc hn
      rw [Opt.foldRange.go, if_pos (by omega), ih (i + 1) _ (by omega), hn, List.range'_succ,
        List.foldl_cons, show hi - (i + 1) = n by omega]
  exact key _ lo init rfl

/-! ### The passes in order -/

/-- `out` comes from `rows` through rows passes that keep the inputs and the canonical form. -/
structure Reached [Fact p.Prime] (good : (ℕ → ZMod p) → Prop) (rows : Opt.Rows p)
    (out : Opt.Rows p × Opt.RowsOrigin) : Prop where
  /-- A witness of the output gives one of the input that agrees on ONE and the inputs. -/
  sound : ∃ back : (ℕ → ZMod p) → ℕ → ZMod p,
    (∀ w, out.1.Sat w → rows.Sat (back w)) ∧ ∀ w, ∀ i ≤ rows.numInputs, back w i = w i
  /-- A good witness of the input gives one of the output through the wire map. -/
  complete : ∀ w, good w → rows.Sat w → out.1.Sat (w ∘ out.2.wire)
  /-- The passes keep the number of inputs. -/
  numInputs : out.1.numInputs = rows.numInputs
  /-- The wire map keeps ONE and the inputs. -/
  wire_inputs : ∀ j ≤ rows.numInputs, out.2.wire j = j
  /-- Each output wire comes from an input wire. -/
  wire_lt : ∀ j < out.1.numWires, out.2.wire j < rows.numWires
  /-- The output is well formed. -/
  wf : out.1.WF

/-- No pass. -/
theorem Reached.id [Fact p.Prime] {good : (ℕ → ZMod p) → Prop} {rows : Opt.Rows p}
    (hwf : rows.WF) : Reached good rows (rows, .id) where
  sound := ⟨fun w ↦ w, fun _ h ↦ h, fun _ _ _ ↦ rfl⟩
  complete := fun _ _ h ↦ h
  numInputs := rfl
  wire_inputs := fun _ _ ↦ rfl
  wire_lt := fun _ h ↦ h
  wf := hwf

/-- One more pass, which is complete for the witnesses that the good ones give. -/
theorem Reached.step [Fact p.Prime] {good good' : (ℕ → ZMod p) → Prop} {rows : Opt.Rows p}
    {acc : Opt.Rows p × Opt.RowsOrigin} {pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin}
    {back : Opt.Rows p → (ℕ → ZMod p) → ℕ → ZMod p} (h : Reached good rows acc)
    (hp : RowsPass good' pass back acc.1) (hg : ∀ w, good w → good' (w ∘ acc.2.wire)) :
    Reached good rows ((pass acc.1).1, acc.2.andThen (pass acc.1).2) where
  sound := by
    obtain ⟨b, hb, hbi⟩ := h.sound
    refine ⟨fun w ↦ b (back acc.1 w), fun w hw ↦ hb _ (hp.sound w hw), fun w i hi ↦ ?_⟩
    show b (back acc.1 w) i = w i
    rw [hbi _ i hi, hp.back_inputs w i (by rw [h.numInputs]; exact hi)]
  complete := fun w hw hs ↦ hp.complete (w ∘ acc.2.wire) (hg w hw) (h.complete w hw hs)
  numInputs := hp.numInputs.trans h.numInputs
  wire_inputs := fun j hj ↦ by
    show acc.2.wire ((pass acc.1).2.wire j) = j
    rw [hp.wire_inputs j (by rw [h.numInputs]; exact hj), h.wire_inputs j hj]
  wire_lt := fun j hj ↦ h.wire_lt _ (hp.wire_lt j hj)
  wf := hp.wf

/-- One step of `runRows`, a copy of its local `step`. -/
def rowsStep (on : Bool) (pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin)
    (acc : Opt.Rows p × Opt.RowsOrigin) : Opt.Rows p × Opt.RowsOrigin :=
  if on then
    let (rows, before) := acc
    let (rows, origin) := pass rows
    (rows, before.andThen origin)
  else acc

/-- `runRows` is its four steps in order. -/
theorem runRows_eq [Fact p.Prime] (passes : Opt.Passes) (circuit : Circuit) (σ : HashConsSt p)
    (rows : Opt.Rows p) :
    Opt.runRows passes circuit σ rows =
      rowsStep passes.compact Opt.Compact.run (rowsStep passes.freeRows Opt.FreeRows.run
        (rowsStep passes.duplicates Opt.Duplicates.run
          (rowsStep passes.unionFind (Opt.UnionFind.run circuit σ) (rows, .id)))) :=
  rfl

/-- A step of `runRows` with a pass that is a rows pass whenever it runs. -/
theorem Reached.rowsStep [Fact p.Prime] {good good' : (ℕ → ZMod p) → Prop} {rows : Opt.Rows p}
    {acc : Opt.Rows p × Opt.RowsOrigin} {on : Bool}
    {pass : Opt.Rows p → Opt.Rows p × Opt.RowsOrigin}
    {back : Opt.Rows p → (ℕ → ZMod p) → ℕ → ZMod p} (h : Reached good rows acc)
    (hp : on = true → RowsPass good' pass back acc.1) (hg : ∀ w, good w → good' (w ∘ acc.2.wire)) :
    Reached good rows (rowsStep on pass acc) := by
  obtain ⟨r, o⟩ := acc
  cases on with
  | false => exact h
  | true => exact h.step (hp rfl) hg

/-- The rows passes of `compile`, on rows over the layout of the circuit, keep the inputs and the
canonical form, and are complete for the honest witnesses. -/
theorem runRows_reached [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (passes : Opt.Passes) {rows : Opt.Rows p} (hwf : rows.WF)
    (hin : rows.numInputs = n) (hw : rows.numWires = circuit.numVars n + 1) :
    Reached (Honest circuit σ n) rows (Opt.runRows passes circuit (circuit.toCs σ n).σ rows) := by
  rw [runRows_eq]
  have h₀ : Reached (Honest circuit σ n) rows (rows, .id) := Reached.id hwf
  have h₁ := h₀.rowsStep (on := passes.unionFind) (fun _ ↦ unionFind_pass hr hwf hin hw)
    fun _ hw' ↦ hw'
  have h₂ := h₁.rowsStep (on := passes.duplicates) (fun _ ↦ duplicates_pass h₁.wf)
    fun _ _ ↦ trivial
  have h₃ := h₂.rowsStep (on := passes.freeRows) (fun _ ↦ freeRows_pass h₂.wf) fun _ _ ↦ trivial
  exact h₃.rowsStep (on := passes.compact) (fun _ ↦ compact_pass h₃.wf) fun _ _ ↦ trivial

end Clap.SoundComplete
