import Clap.Compiler.Opt.Rows

/-!
# Compaction

`compact` removes the wires past the inputs that no row mentions and numbers the rest in order.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace Compact

/-- For each wire, whether it is ONE, an input, or in some row. -/
def used (rows : Rows p) : Array Bool :=
  let mark (used : Array Bool) (a : Coefficients p) : Array Bool :=
    a.foldl (fun used (i, _) ↦ used.setIfInBounds i true) used
  let used := foldRange 0 (rows.numInputs + 1) (Array.replicate rows.numWires false)
    fun used i ↦ used.setIfInBounds i true
  foldIdx rows.rows used fun used row _ ↦ mark (mark (mark used row.A) row.B) row.C

/-- The wires `run` keeps, in order. -/
def wireOf (rows : Rows p) : Array ℕ :=
  foldIdx (used rows) #[] fun wires u i ↦ if u then wires.push i else wires

/-- `rows` over the wires they use. -/
def run (rows : Rows p) : Rows p × RowsOrigin :=
  let wires := wireOf rows
  let index := foldIdx wires (Array.replicate rows.numWires 0) fun index w j ↦ index.set! w j
  let rename (a : Coefficients p) : Coefficients p := a.map fun (i, c) ↦ (index[i]?.getD i, c)
  (⟨wires.size, rows.numInputs, mapLoop rows.rows fun q ↦ ⟨rename q.A, rename q.B, rename q.C⟩⟩,
    ⟨fun r ↦ r, fun j ↦ wires[j]?.getD j⟩)

/-- A witness of the wires of `rows` from one of the wires `run` keeps, with the others `0`. -/
def embed (rows : Rows p) (w : ℕ → ZMod p) (i : ℕ) : ZMod p :=
  match (wireOf rows).idxOf? i with
  | some j => w j
  | none => 0

/-- Every wire past the inputs is in some row. -/
def isNormal (rows : Rows p) : Bool :=
  foldIdx (used rows) true fun ok u _ ↦ ok && u

end Compact

def compact : Pass p := { name := "compact", rows := fun _ ↦ Compact.run }

end Clap.Opt
