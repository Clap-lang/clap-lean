import Clap.Compiler.toR1CS

/-!
# Optimization passes

A pass rewrites a constraint system before lowering, the rows after the acceptance check, or both.
-/

namespace Clap

/-- No two nodes of `σ` are equal. -/
def HashConsSt.distinct {p : ℕ} (σ : HashConsSt p) : Bool := σ.index.size == σ.size

/-- Number of assertions `Circuit.toCs` pushes for `gate` -/
def ConstraintSystem.gateAssertions : Gate → Nat
  | .eq0 _ => ConstraintSystem.eq0.num_constraints
  | .share _ => ConstraintSystem.share.num_constraints
  | .isZero _ => ConstraintSystem.isZero.num_constraints
  | .num2bits w _ => ConstraintSystem.num2bits.num_constraints w
  | .fpmul w k .. => ConstraintSystem.fpMul.num_constraints w k

namespace Opt

open ConstraintSystem (NormalQuadratic)

universe u v

/-- `f` over the elements of `as` and their indices -/
def foldIdx {α : Type u} {β : Type v} (as : Array α) (init : β) (f : β → α → ℕ → β) : β :=
  go 0 init
where
  go (i : ℕ) (acc : β) : β :=
    if h : i < as.size then go (i + 1) (f acc as[i] i) else acc
  termination_by as.size - i

/-- `f` over `lo, lo + 1, …, hi - 1`, as a loop. -/
def foldRange {β : Type u} (lo hi : ℕ) (init : β) (f : β → ℕ → β) : β :=
  go lo init
where
  go (i : ℕ) (acc : β) : β :=
    if i < hi then go (i + 1) (f acc i) else acc
  termination_by hi - i

/-- `f` on each element of `as`, as a loop. -/
def mapLoop {α : Type u} {β : Type v} (as : Array α) (f : α → β) : Array β :=
  foldIdx as (.emptyWithCapacity as.size) fun out a _ ↦ out.push (f a)

variable {p : ℕ}

/-- Where the pieces of a pass's output come from. -/
structure Origin where
  /-- the input assertion behind each output assertion -/
  assertion : ℕ → ℕ
  /-- the input node behind each output node -/
  node : ExprRef → ExprRef

namespace Origin

def id : Origin := ⟨fun a ↦ a, fun r ↦ r⟩

/-- `first`, then `second`, back to the input of `first`. -/
def andThen (first second : Origin) : Origin := ⟨first.assertion ∘ second.assertion, first.node ∘ second.node⟩

end Origin

/-- Rows over wire 0 (ONE), the inputs at wires `1` to `numInputs`, then the other wires. -/
structure Rows (p : ℕ) where
  numWires : ℕ
  numInputs : ℕ
  rows : Array (NormalQuadratic p)

/-- The circuit and the system `toCs` made of it, which a rows pass may read. -/
structure Source (p : ℕ) where
  circuit : Circuit
  cs : ConstraintSystem p
  /-- whether the rows are on the wires the lowering gave the circuit's slots -/
  lowered : Bool := true

/-- Where the rows and wires of a rows pass's output come from. -/
structure RowsOrigin where
  /-- the input row behind each output row -/
  row : ℕ → ℕ
  /-- the input wire behind each output wire -/
  wire : ℕ → ℕ

namespace RowsOrigin

def id : RowsOrigin := ⟨fun r ↦ r, fun w ↦ w⟩

/-- `first`, then `second`, back to the input of `first`. -/
def andThen (first second : RowsOrigin) : RowsOrigin := ⟨first.row ∘ second.row, first.wire ∘ second.wire⟩

/-- Whether each of the `numWires` wires is the input wire of the same number. -/
def keepsWires (origin : RowsOrigin) (numWires : ℕ) : Bool :=
  foldRange 0 numWires true fun same w ↦ same && origin.wire w == w

end RowsOrigin

/-- An optimization pass, on the system before lowering and on the rows after the acceptance
check. -/
structure Pass (p : ℕ) where
  name : String
  run : ConstraintSystem p → ConstraintSystem p × Origin := fun cs ↦ (cs, .id)
  rows : Source p → Rows p → Rows p × RowsOrigin := fun _ rows ↦ (rows, .id)
  /-- the rows stage keeps the number of every wire -/
  keepsWires : Bool := false

/-- The passes in order. -/
def runPasses : List (Pass p) → ConstraintSystem p → ConstraintSystem p × Origin
  | [], cs => (cs, .id)
  | pass :: rest, cs =>
    let (cs₁, origin₁) := pass.run cs
    let (cs₂, origin₂) := runPasses rest cs₁
    (cs₂, origin₁.andThen origin₂)

/-- The rows stages of the passes in order. -/
def runRows : List (Pass p) → Source p → Rows p → Rows p × RowsOrigin
  | [], _, rows => (rows, .id)
  | pass :: rest, source, rows =>
    let (rows₁, origin₁) := pass.rows source rows
    let lowered := source.lowered && rows₁.numWires == rows.numWires && (pass.keepsWires || origin₁.keepsWires rows₁.numWires)
    let (rows₂, origin₂) := runRows rest { source with lowered } rows₁
    (rows₂, origin₁.andThen origin₂)

end Opt

end Clap
