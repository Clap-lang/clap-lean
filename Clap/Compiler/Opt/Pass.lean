import Clap.Compiler.toR1CS

/-!
# Pass basics

Loops, the rows a rows pass rewrites, and where its rows and wires come from.
-/

namespace Clap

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

/-- Rows over wire 0 (ONE), the inputs at wires `1` to `numInputs`, then the other wires. -/
structure Rows (p : ℕ) where
  numWires : ℕ
  numInputs : ℕ
  rows : Array (NormalQuadratic p)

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

end RowsOrigin

/-- The rows at the increasing indices `kept`, and the input row behind each. -/
def Rows.select (rows : Rows p) (kept : Array ℕ) : Rows p × RowsOrigin :=
  ({ rows with rows := foldIdx kept (.emptyWithCapacity kept.size) fun out j _ ↦
      match rows.rows[j]? with
      | some q => out.push q
      | none => out },
    ⟨fun j ↦ kept[j]?.getD j, fun w ↦ w⟩)

end Opt

end Clap
