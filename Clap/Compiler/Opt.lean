import Clap.Compiler.Opt.Cfold
import Clap.Compiler.Opt.UnionFind
import Clap.Compiler.Opt.Duplicates
import Clap.Compiler.Opt.FreeRows
import Clap.Compiler.Opt.Compact

/-!
# Optimization passes

`cfold` rewrites the constraint system before lowering. `unionFind`, `duplicates`, `freeRows` and
`compact` rewrite the rows after the acceptance check, in that order.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Which passes run. They run in the order of the fields. -/
structure Passes where
  cfold : Bool := false
  unionFind : Bool := false
  duplicates : Bool := false
  freeRows : Bool := false
  compact : Bool := false
  deriving BEq, Repr

/-- Every pass. -/
def all : Passes := ⟨true, true, true, true, true⟩

/-- The passes with these names. -/
def byNames (names : List String) : Except String Passes :=
  names.foldlM (init := {}) fun passes name ↦
    match name with
    | "cfold" => pure { passes with cfold := true }
    | "unionFind" => pure { passes with unionFind := true }
    | "duplicates" => pure { passes with duplicates := true }
    | "freeRows" => pure { passes with freeRows := true }
    | "compact" => pure { passes with compact := true }
    | _ => throw s!"unknown pass {name}, the passes are cfold, unionFind, duplicates, freeRows \
        and compact"

/-- `cfold` on `cs` when it runs, with the input node behind each node. -/
def runCs (passes : Passes) (cs : ConstraintSystem p) : ConstraintSystem p × (ExprRef → ExprRef) :=
  if passes.cfold then Cfold.run cs else (cs, fun r ↦ r)

/-- The rows passes in order, on rows lowered from `circuit` and its heap `σ`. -/
def runRows (passes : Passes) (circuit : Circuit) (σ : HashConsSt p) (rows : Rows p) :
    Rows p × RowsOrigin :=
  let step (on : Bool) (pass : Rows p → Rows p × RowsOrigin) (acc : Rows p × RowsOrigin) :=
    if on then
      let (rows, before) := acc
      let (rows, origin) := pass rows
      (rows, before.andThen origin)
    else acc
  (rows, .id)
    |> step passes.unionFind (fun rows ↦ (UnionFind.run circuit σ rows, .id))
    |> step passes.duplicates Duplicates.run
    |> step passes.freeRows FreeRows.run
    |> step passes.compact Compact.run

end Clap.Opt
