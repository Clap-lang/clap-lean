import Clap.Compiler.Opt.Poly
import Clap.Compiler.Opt.Settings

/-!
# Duplicate rows

The pass that drops rows that are `0 = 0` or repeat an earlier row.
-/

namespace Clap.Opt

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace Duplicates

/-- How rows are compared. -/
inductive RowKey where
  /-- by `RowForm` -/
  | normal
  /-- by the monic polynomial `A * B - C` -/
  | poly
  deriving BEq, Repr

/-- How rows are compared, and their parameters. -/
structure Config where
  /-- how rows are compared for duplicates -/
  key : RowKey := .poly
  /-- polynomials with more monomials compare by structure -/
  polyTerms : ℕ := 64
  deriving BEq, Repr

/-- Whether `q` has a factor without terms and no right side, so it is `0 = 0`. -/
def zeroRow (q : ConstraintSystem.NormalQuadratic p) : Bool := (q.A.isEmpty || q.B.isEmpty) && q.C.isEmpty

/-- The indices of the rows that are not `0 = 0` and repeat no earlier row by `config.key`. -/
def keep (config : Config) (rows : Rows p) : Array ℕ :=
  match config.key with
  | .normal => firstOfEach rows.rows (fun q ↦ if zeroRow q then RowForm.lin [] else q.normal) RowForm.trivial
  | .poly =>
    firstOfEach rows.rows
      (fun q ↦ if zeroRow q then PolyRow.form (.lin []) else q.polyForm config.polyTerms)
      PolyRow.trivial

/-- The rows that are `0 = 0` or repeat an earlier row by `config.key` go. -/
def run (config : Config) (rows : Rows p) : Rows p × RowsOrigin :=
  let kept := keep config rows
  (rows.select kept, ⟨fun j ↦ kept[j]?.getD j, fun w ↦ w⟩)

/-- No row is `0 = 0` and no two rows have the same normal form. -/
def isNormal (rows : Rows p) : Bool := (keep { key := .normal } rows).size == rows.rows.size

/-- The pass with this configuration. -/
def pass (config : Config := {}) : Pass p := { name := "duplicates", rows := fun _ ↦ run config, keepsWires := true }

/-- The settings of `duplicates`. -/
def settings : Settings Config where
  pass := "duplicates"
  choices := [("rowkey", [("poly", ({ · with key := .poly })), ("normal", ({ · with key := .normal }))])]
  numbers := [("polyterms", fun n c ↦ { c with polyTerms := n })]

/-- The default configuration with these settings applied in order. -/
def Config.ofSettings (names : List String) : Except String Config := settings.apply {} names

end Duplicates

def duplicates : Pass p := Duplicates.pass {}

end Clap.Opt
