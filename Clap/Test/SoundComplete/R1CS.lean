import Clap.SoundComplete.Stages.RowsToR1CS
import Clap.Test.R1CS.Pipeline
import Clap.Test.SoundComplete.Mirror

/-! A Bool mirror of `R1CSv1.Sat`, proved equal to it, against `firstFailingRow` and `checkOutput`
on the test programs. -/

namespace Clap.Test.SoundComplete.R1CS

open Clap.SoundComplete Clap.Serialize Clap.ConstraintSystem Clap.Test.SoundComplete
open Clap.Test.R1CS.Pipeline HashConsM

variable {p : ℕ}

/-! ### The mirror -/

/-- `lc`, term by term. -/
def lcB (w : ℕ → ZMod p) : List (UInt32 × ℕ) → ZMod p
  | [] => 0
  | (i, c) :: ts => (c : ZMod p) * w i.toNat + lcB w ts

theorem lcB_eq (w : ℕ → ZMod p) (ts : Array (UInt32 × ℕ)) : lcB w ts.toList = lc w ts := by
  unfold lc
  induction ts.toList with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i, c⟩ := t
    simp [lcB, ih]

/-- Whether constraint `c` holds under `w`. -/
def rowB (w : ℕ → ZMod p) (c : Constraint) : Bool :=
  lcB w c.termsA.toList * lcB w c.termsB.toList == lcB w c.termsC.toList

/-- `R1CSv1.Sat`, constraint by constraint. -/
def satB (r : R1CSv1) (w : ℕ → ZMod p) : Bool :=
  (w 0 == 1) && Opt.foldRange 0 r.constraints.size true fun ok j ↦ ok && rowB w r.constraints[j]!

theorem satB_iff {r : R1CSv1} {w : ℕ → ZMod p} : satB r w = true ↔ r.Sat w := by
  rw [satB, Bool.and_eq_true, foldRange_and_iff, beq_iff_eq]
  simp only [Nat.zero_le, true_implies, rowB, beq_iff_eq, lcB_eq]
  refine and_congr Iff.rfl ⟨fun h c hc ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
    have := h j hj
    rwa [getElem!_pos r.constraints j hj] at this
  · rw [getElem!_pos r.constraints j hj]
    exact h _ (Array.getElem_mem hj)

/-! ### The test programs -/

/-- The R1CS and the witness of `compileWithWitness`, or the empty ones. -/
def compiledOf {p : ℕ} [Fact p.Prime] (prog : ClapM p Unit) [HasTrace prog]
    (pub prv : Array (ZMod p)) (passes : Opt.Passes) : R1CSv1 × Witness :=
  (compileWithWitness prog pub prv passes).toOption.getD default

/-- On the witness of `compileWithWitness`, and with each value of one wire changed, `satB` and
`firstFailingRow` agree, and `checkOutput` passes on the witness. -/
def agrees {p : ℕ} [Fact p.Prime] (prog : ClapM p Unit) [HasTrace prog] (pub prv : Array (ZMod p))
    (passes : Opt.Passes) : Bool :=
  let (r, wt) := compiledOf prog pub prv passes
  let changed (j v : ℕ) : Witness := { wt with elements := wt.elements.set! j v }
  (compileWithWitness prog pub prv passes).toOption.isSome &&
    (checkOutput r wt).toOption.isSome && satB r (wireValue p wt) &&
    Opt.foldRange 1 wt.elements.size true fun ok j ↦ Opt.foldRange 0 p ok fun ok v ↦
      ok && (satB r (wireValue p (changed j v)) ==
        (firstFailingRow r (changed j v).elements).isNone)

/-- The pass sets of the checks. -/
def passSets : List Opt.Passes := [{}, Opt.all]

example : passSets.all fun passes ↦ [agrees sharedProgram #[2, 3, 4] #[] passes,
    agrees sharedProgram #[2] #[3, 4] passes, agrees dotSharedProgram #[1, 3, 2] #[] passes,
    agrees chainProgram #[2, 3, 2] #[] passes, agrees bitsProgram #[3, 0, 0] #[] passes,
    agrees isZeroProgram #[2, 2, 0] #[] passes, agrees isZeroSharedProgram #[0, 3, 0] #[] passes,
    agrees earlyOutputProgram #[3] #[] passes, agrees linearProgram #[1, 2, 3] #[] passes,
    agrees productProgram #[2, 3, 6] #[] passes].all id := by
  native_decide

/-- The wires that some row reads. -/
def readWires (r : R1CSv1) : List ℕ :=
  (r.constraints.toList.flatMap fun c ↦
    (c.termsA ++ c.termsB ++ c.termsC).toList.map (·.1.toNat)).eraseDups

/-- The changes of one wire that a row reads, to each other value, that still satisfy the R1CS. -/
def survivors {p : ℕ} [Fact p.Prime] (prog : ClapM p Unit) [HasTrace prog]
    (pub prv : Array (ZMod p)) (passes : Opt.Passes) : List (ℕ × ℕ) :=
  let (r, wt) := compiledOf prog pub prv passes
  let wires := (readWires r).toArray
  Opt.foldRange 0 wires.size [] fun acc k ↦
    let j := wires[k]!
    Opt.foldRange 0 p acc fun acc v ↦
      if v != (wt.elements[j]?.getD 0) &&
          satB r (wireValue p { wt with elements := wt.elements.set! j v }) then (j, v) :: acc
      else acc

-- The honest witness passes and every change of one wire that a row reads fails.
example : passSets.all fun passes ↦ [survivors sharedProgram #[2, 3, 4] #[] passes,
    survivors dotSharedProgram #[1, 3, 2] #[] passes, survivors chainProgram #[2, 3, 2] #[] passes,
    survivors linearProgram #[1, 2, 3] #[] passes,
    survivors productProgram #[2, 3, 6] #[] passes].all (· == []) := by
  native_decide

-- isZero of 0 leaves its inverse, wire 4, free.
example : passSets.all fun passes ↦ survivors isZeroProgram #[2, 2, 0] #[] passes ==
    [(4, 6), (4, 5), (4, 4), (4, 3), (4, 2), (4, 1)] := by
  native_decide

-- With the passes the second bit is the form `4x + 3b₀`, so `x = 1` with `b₀ = 1` is the
-- decomposition of 1.
example : survivors bitsProgram #[3, 0, 0] #[] {} == [] &&
    survivors bitsProgram #[3, 0, 0] #[] Opt.all == [(1, 1)] := by
  native_decide

-- At x = 0 the product x·y is 0 for every y, and isZero of it leaves its inverse, wire 5, free
-- until freeRows drops the inverse's row.
example : survivors isZeroSharedProgram #[0, 3, 0] #[] {} == [(5, 6), (5, 5), (5, 4), (5, 3),
      (5, 2), (5, 1), (2, 6), (2, 5), (2, 4), (2, 2), (2, 1), (2, 0)] &&
    survivors isZeroSharedProgram #[0, 3, 0] #[] Opt.all ==
      [(2, 6), (2, 5), (2, 4), (2, 2), (2, 1), (2, 0)] := by
  native_decide

/-! ### `Sat`, `Accepts` and `toClapM` hold on examples -/

/-- The R1CS of `sharedProgram`. -/
def sharedR1CS : R1CSv1 := (compiledOf sharedProgram #[2, 3, 4] #[] {}).1

/-- The witness of `sharedProgram` at 2, 3 and 4. -/
def sharedWires : ℕ → ZMod 7 := wireValue 7 (compiledOf sharedProgram #[2, 3, 4] #[] {}).2

example : sharedR1CS.Sat sharedWires := satB_iff.mp (by native_decide)
example : ¬ sharedR1CS.Sat (Function.update sharedWires 3 0) := by
  rw [← satB_iff]
  native_decide
example : ¬ sharedR1CS.Sat (Function.update sharedWires 0 2) := by
  rw [← satB_iff]
  native_decide

example : sharedR1CS.Accepts fun i ↦ ([2, 3, 4] : List (ZMod 7)).getD i 0 :=
  ⟨sharedWires, satB_iff.mp (by native_decide), by native_decide⟩

/-- `sharedProgram` with an allocator that makes its three inputs. -/
def sharedAp : AllocatedProgram 7 where
  InputT := Unit
  program := fun _ ↦ sharedProgram
  numAlloc := 3
  allocate := do
    discard (mkVar 0)
    discard (mkVar 1)
    discard (mkVar 2)

-- `toClapM` runs the allocator, then the program on the rest of the heap.
example : (sharedAp.toClapM.getCircuit 3 {}).size == (sharedProgram.getCircuit 3 {}).size &&
    (sharedAp.toClapM.getHashConsState 3 {}).size == (sharedProgram.getHashConsState 3 {}).size &&
    (compile sharedAp.toClapM 3 0).toOption.map (·.constraints.size) == some 2 := by
  native_decide

end Clap.Test.SoundComplete.R1CS
