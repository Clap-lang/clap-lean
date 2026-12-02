import Clap.Compiler.Opt.Pass

/-!
# Compaction

`compact` removes the wires past the inputs that no row mentions and numbers the rest in order.
-/

namespace Clap.Opt.Compact

open ConstraintSystem

variable {p : ℕ}

/-- The wires `run` keeps in order, ONE, the inputs and every wire of some row. -/
def kept (rows : Rows p) : Array ℕ :=
  let mark (used : Array Bool) (a : Coefficients p) : Array Bool :=
    a.foldl (fun used (i, _) ↦ used.setIfInBounds i true) used
  let used := foldRange 0 (rows.numInputs + 1) (Array.replicate rows.numWires false)
    fun used i ↦ used.setIfInBounds i true
  let used := foldIdx rows.rows used fun used row _ ↦ mark (mark (mark used row.A) row.B) row.C
  foldIdx used #[] fun wires u i ↦ if u then wires.push i else wires

/-- `rows` over the wires they use. -/
def run (rows : Rows p) : Rows p × RowsOrigin :=
  let wires := kept rows
  let index := foldIdx wires (Array.replicate rows.numWires 0) fun index w j ↦ index.set! w j
  let rename (a : Coefficients p) : Coefficients p := a.map fun (i, c) ↦ (index[i]?.getD i, c)
  (⟨wires.size, rows.numInputs, mapLoop rows.rows fun q ↦ ⟨rename q.A, rename q.B, rename q.C⟩⟩,
    ⟨fun r ↦ r, fun j ↦ wires[j]?.getD j⟩)

/-- A witness of the wires of `rows` from one of the wires `run` keeps, with the others `0`. -/
def embed (rows : Rows p) (w : ℕ → ZMod p) : ℕ → ZMod p :=
  let wires := kept rows
  fun i ↦ match wires.idxOf? i with
    | some j => w j
    | none => 0

/-- Every wire past the inputs is in some row. -/
def isNormal (rows : Rows p) : Bool := (kept rows).size == rows.numWires

end Clap.Opt.Compact
