import Clap.SoundComplete.R1CS
import Clap.SoundComplete.MonotonicSpec
import Clap.Compiler.Compile

/-! S0, the front end. `compile` and `compileWithWitness` as the pipeline they run, and the
allocation check as the model's well-formedness. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

universe u v

variable {p : ℕ}

/-- The store that holds `T[i]` at slot `i`, as `runSpec` and `getConstraints` build it. -/
def traceStore (T : Array (ZMod p)) : VarStore p := .ofArray (T.zipIdx.map Prod.swap)

/-- Every operand of each gate is a ref of `σ` over inputs and outputs of earlier gates. -/
def _root_.Clap.Circuit.ReadsAllocated (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) : Prop :=
  ∀ i (hi : i < circuit.size), ∀ e ∈ Gate.args circuit[i],
    VarsIn σ e (Set.Iio (n + Circuit.numAllocStep (circuit.take i)))

/-- ONE then the trace, the wires `compileWithWitness` checks the rows on. -/
def fullWires (T : Array (ZMod p)) (i : ℕ) : ZMod p := if i = 0 then 1 else T[i - 1]?.getD 0

/-- The lowering, the rows passes and the R1CS of `compile` succeed with these results. -/
def Lowers [Fact p.Prime] (passes : Opt.Passes) (circuit : Circuit) (cs : ConstraintSystem p)
    (nPub nPrv numVars : ℕ) (base : Array (NormalQuadratic p)) (out : Opt.Rows p × Opt.RowsOrigin)
    (r : R1CSv1) : Prop :=
  lowerRows (Opt.runCs passes cs).1 nPub nPrv numVars = .ok base ∧
    Opt.runRows passes circuit cs.σ ⟨numVars + 1, nPub + nPrv, base⟩ = out ∧
    rowsToR1CS out.1.rows nPub nPrv out.1.numWires out.2.wire (numVars + 1) = .ok r

/-- One run of a program is its circuit, its heap and their constraint system. -/
theorem runProgram_eq [Fact p.Prime] (prog : ClapM p Unit) (n : ℕ) :
    runProgram prog n = (prog.getCircuit n {}, prog.getHashConsState n {},
      (prog.getCircuit n {}).toCs (prog.getHashConsState n {}) n) :=
  rfl

/-- Run at `ap.numAlloc`, the program of `ap` gives the circuit and heap of `getCircuit`. -/
theorem runProgram_toClapM [Fact p.Prime] (ap : AllocatedProgram p) :
    runProgram ap.toClapM ap.numAlloc =
      (ap.getCircuit.1, ap.getCircuit.2, ap.getCircuit.1.toCs ap.getCircuit.2 ap.numAlloc) := by
  sorry

/-- `compile` succeeds exactly when the allocation check passes and the lowering, the passes and
the R1CS succeed. -/
theorem compile_eq_ok_iff [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog] {nPub nPrv : ℕ}
    {passes : Opt.Passes} {circuit : Circuit} {σ : HashConsSt p} {cs : ConstraintSystem p}
    (hrun : runProgram prog (nPub + nPrv) = (circuit, σ, cs)) {r : R1CSv1} :
    compile prog nPub nPrv passes = .ok r ↔
      firstUnallocatedRead circuit σ (nPub + nPrv) = none ∧
        ∃ base out,
          Lowers passes circuit cs nPub nPrv (circuit.numVars (nPub + nPrv)) base out r := by
  sorry

/-- `compileWithWitness` succeeds exactly when `compile` would, the witness generator and `toWtns`
succeed, and the lowered rows hold on ONE and the trace. -/
theorem compileWithWitness_eq_ok_iff [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {circuit : Circuit} {σ : HashConsSt p}
    {cs : ConstraintSystem p} (hrun : runProgram prog (pub ++ prv).size = (circuit, σ, cs))
    {r : R1CSv1} {wt : Witness} :
    compileWithWitness prog pub prv passes = .ok (r, wt) ↔
      firstUnallocatedRead circuit σ (pub ++ prv).size = none ∧
        ∃ base out values,
          Lowers passes circuit cs pub.size prv.size (circuit.numVars (pub ++ prv).size) base
            out r ∧
          (circuit.toWg σ (pub ++ prv).size).run? (pub ++ prv).toVector = .ok values ∧
          Compilation.toWtns ⟨r, circuit.numVars (pub ++ prv).size⟩ values = .ok wt ∧
          firstFailingQuadratic base (fullWires values) = none := by
  sorry

/-- The guard passes only on a witness that starts with ONE and satisfies every row. -/
theorem checkOutput_ok {r : R1CSv1} {wt : Witness} (h : checkOutput r wt = .ok ()) :
    wt.elements[0]? = some 1 ∧ firstFailingRow r wt.elements = none := by
  sorry

/-- The allocation check passes exactly when every gate reads allocated refs. -/
theorem firstUnallocatedRead_eq_none_iff [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p}
    {n : ℕ} : firstUnallocatedRead circuit σ n = none ↔ circuit.ReadsAllocated σ n := by
  sorry

/-- On inputs of size `n`, reading allocated refs is the model's well-formedness. -/
theorem readsAllocated_iff_wellFormed {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (x : Vector (ZMod p) n) :
    circuit.ReadsAllocated σ n ↔ circuit.wellFormed (traceStore x.toArray) σ n := by
  sorry

/-- `foldIdx` is a fold over the elements and their indices. -/
theorem _root_.Clap.Opt.foldIdx_eq {α : Type u} {β : Type v} (as : Array α) (init : β)
    (f : β → α → ℕ → β) :
    Opt.foldIdx as init f = as.toList.zipIdx.foldl (fun acc (a, i) ↦ f acc a i) init := by
  sorry

end Clap.SoundComplete
