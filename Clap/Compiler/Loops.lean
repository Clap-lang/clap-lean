import Mathlib.Data.Nat.Notation

/-!
# Loops

Loops over arrays and index ranges.
-/

namespace Clap.Opt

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

/-- The indices of the true entries of `bs`, in order. -/
def trueIndices (bs : Array Bool) : Array ℕ :=
  foldIdx bs #[] fun out b i ↦ if b then out.push i else out

end Clap.Opt
