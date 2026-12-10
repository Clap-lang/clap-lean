import Clap.SoundComplete.Compile
import Clap.Test.SoundComplete.R1CS
import Clap.Examples.RangeCheckedLessThan

/-! Bool mirrors of the stages' Props, the hypotheses of every statement on one example, exhaustive
checks of the compiler theorems on tiny programs, an fpmul probe, planted bugs, and the corollary
for `rangeCheckedLessThanProgram`. -/

namespace Clap.Test.SoundComplete.Compile

open Clap.SoundComplete Clap.Serialize Clap.ConstraintSystem Clap.Test.SoundComplete
open Clap.Test.SoundComplete.R1CS HashConsM
open EvalSt (stepConstraint)

attribute [local instance] instDecidableStepConstraint

variable {p : ℕ}

/-! ### Mirrors -/

/-- Whether every ref evaluates under `Γ`. -/
def allEvalB (Γ : VarStore p) (σ : HashConsSt p) : List ExprRef → Bool
  | [] => true
  | e :: es => ([Γ, σ|e]).isSome && allEvalB Γ σ es

theorem allEvalB_iff {Γ : VarStore p} {σ : HashConsSt p} :
    ∀ {es : List ExprRef}, allEvalB Γ σ es = true ↔ ∀ e ∈ es, ([Γ, σ|e]).isSome = true
  | [] => by simp [allEvalB]
  | e :: es => by simp [allEvalB, allEvalB_iff]

/-- The model's constraints on the gates `gs` from `st`, gate by gate. -/
def modelGo (σ : HashConsSt p) : List Gate → EvalSt p → Bool
  | [], _ => true
  | g :: gs, st => (allEvalB st.varStore σ (Gate.args g) &&
      decide (stepConstraint g fun e ↦ ([st.varStore, σ|e]).getD 0)) && modelGo σ gs (st.step g σ)

theorem modelGo_iff (σ : HashConsSt p) : ∀ (gs : List Gate) (st : EvalSt p),
    (gs.foldl (EvalSt.step (σ := σ)) st).constraints ↔ st.constraints ∧ modelGo σ gs st = true
  | [], st => by simp [modelGo]
  | g :: gs, st => by
    simp only [List.foldl_cons]
    rw [modelGo_iff σ gs, EvalSt.constraints_step_iff]
    simp only [modelGo, Bool.and_eq_true, allEvalB_iff, decide_eq_true_eq]
    tauto

/-- The model's constraints of `circuit` from `n` allocations and the store `Γ`. -/
def modelB (circuit : Circuit) (Γ : VarStore p) (σ : HashConsSt p) (n : ℕ) : Bool :=
  modelGo σ circuit.toList ⟨n, Γ, True⟩

theorem modelB_iff {circuit : Circuit} {Γ : VarStore p} {σ : HashConsSt p} {n : ℕ} :
    modelB circuit Γ σ n = true ↔ [Γ, σ, n|circuit]ₑ.constraints := by
  show modelGo σ circuit.toList ⟨n, Γ, True⟩ = true ↔
    (circuit.foldl (EvalSt.step (σ := σ)) ⟨n, Γ, True⟩).constraints
  rw [← Array.foldl_toList, modelGo_iff]
  simp

/-- `getConstraints`, gate by gate. -/
def getConstraintsB (ap : AllocatedProgram p) (x : Vector (ZMod p) ap.numAlloc) : Bool :=
  modelB ap.getCircuit.1 (traceStore x.toArray) ap.getCircuit.2 ap.numAlloc

theorem getConstraintsB_iff {ap : AllocatedProgram p} {x : Vector (ZMod p) ap.numAlloc} :
    getConstraintsB ap x = true ↔ ap.getConstraints x := by
  rw [getConstraintsB, modelB_iff, getConstraints_iff]

/-- Whether every variable of ref `e` is below `bound`, by recursion as `varSet`. -/
def varsBelowB (σ : HashConsSt p) (bound : ℕ) (e : ExprRef) : Bool :=
  match _h : σ.exprs[e]? with
  | some (.c _) => true
  | some (.v i) => decide (i < bound)
  | some (.binary_op l r _) => varsBelowB σ bound l && varsBelowB σ bound r
  | none => true
termination_by e
decreasing_by
  all_goals
    have hlt : e < σ.exprs.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at _h
      cases _h
    have hw := σ.wellFormed e hlt
    have hw' : l < e ∧ r < e := by simp_all [CacheExpr.wellFormed]
    first | exact hw'.1 | exact hw'.2

theorem varsBelowB_iff (σ : HashConsSt p) (b : ℕ) (e : ExprRef) :
    varsBelowB σ b e = true ↔ ⦃e, σ⦄.varSet ⊆ Set.Iio b := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [varsBelowB]
    split
    · rename_i k h
      simp only [true_iff]
      intro v hv
      rw [Expr.varSet] at hv
      split at hv <;> simp_all [Expr.deref]
    · rename_i i h
      rw [decide_eq_true_iff]
      constructor
      · intro hi v hv
        rw [varSet.mem_varSet_of_deref_v (e := ⦃e, σ⦄) h] at hv
        subst hv
        exact hi
      · intro hs
        exact hs ((varSet.mem_varSet_of_deref_v (e := ⦃e, σ⦄) h).mpr rfl)
    · rename_i l r op h
      have hlt : e < σ.exprs.size := by
        by_contra hge
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
        cases h
      have hw := σ.wellFormed e hlt
      have hw' : l < e ∧ r < e := by simp_all [CacheExpr.wellFormed]
      rw [Bool.and_eq_true, ih l hw'.1, ih r hw'.2]
      constructor
      · rintro ⟨hl, hr⟩ v hv
        rcases (varSet.mem_varSet_of_deref_binOp (e := ⦃e, σ⦄) h).mp hv with hv | hv
        · exact hl hv
        · exact hr hv
      · intro hs
        exact ⟨fun v hv ↦ hs ((varSet.mem_varSet_of_deref_binOp (e := ⦃e, σ⦄) h).mpr (.inl hv)),
          fun v hv ↦ hs ((varSet.mem_varSet_of_deref_binOp (e := ⦃e, σ⦄) h).mpr (.inr hv))⟩
    · rename_i h
      simp only [true_iff]
      intro v hv
      rw [Expr.varSet] at hv
      split at hv <;> simp_all [Expr.deref]

/-- Whether each ref is in the heap with every variable below `bound`. -/
def argsBelowB (σ : HashConsSt p) (bound : ℕ) : List ExprRef → Bool
  | [] => true
  | e :: es => (decide (e < σ.size) && varsBelowB σ bound e) && argsBelowB σ bound es

theorem argsBelowB_iff {σ : HashConsSt p} {bound : ℕ} :
    ∀ {es : List ExprRef}, argsBelowB σ bound es = true ↔ ∀ e ∈ es, VarsIn σ e (Set.Iio bound)
  | [] => by simp [argsBelowB]
  | e :: es => by simp [argsBelowB, argsBelowB_iff, VarsIn, varsBelowB_iff]

/-- `Circuit.ReadsAllocated`, gate by gate. -/
def readsAllocatedB (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) : Bool :=
  Opt.foldRange 0 circuit.size true fun ok i ↦
    ok && argsBelowB σ (n + Circuit.numAllocStep (circuit.take i)) (Gate.args circuit[i]!)

theorem readsAllocatedB_iff {circuit : Circuit} {σ : HashConsSt p} {n : ℕ} :
    readsAllocatedB circuit σ n = true ↔ circuit.ReadsAllocated σ n := by
  rw [readsAllocatedB, foldRange_and_iff]
  simp only [Nat.zero_le, true_implies, argsBelowB_iff, Circuit.ReadsAllocated]
  constructor
  · intro h i hi
    have := h i hi
    rwa [getElem!_pos circuit i hi] at this
  · intro h i hi
    rw [getElem!_pos circuit i hi]
    exact h i hi

/-- `ConstraintSystem.VarsBelow`, assertion by assertion. -/
def varsBelowCsB (cs : ConstraintSystem p) (m : ℕ) : Bool := argsBelowB cs.σ m cs.eq0s.toList

theorem varsBelowCsB_iff {cs : ConstraintSystem p} {m : ℕ} :
    varsBelowCsB cs m = true ↔ cs.VarsBelow m := by
  rw [varsBelowCsB, argsBelowB_iff]
  simp [ConstraintSystem.VarsBelow]

theorem runSpec_iff {cs : ConstraintSystem p} {T : Array (ZMod p)} :
    cs.runSpec T = true ↔ cs.Sat T := by
  simp only [ConstraintSystem.runSpec, ConstraintSystem.Sat, traceStore, Array.all_eq_true,
    beq_iff_eq]
  exact ⟨fun h e he ↦ by obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he; exact h i hi,
    fun h i hi ↦ h _ (Array.getElem_mem hi)⟩

/-- Whether row `q` holds under `w`. -/
def holdsB [Fact p.Prime] (q : NormalQuadratic p) (w : ℕ → ZMod p) : Bool :=
  evalCoeffs w q.A * evalCoeffs w q.B == evalCoeffs w q.C

/-- `Opt.Rows.Sat`, row by row. -/
def rowsSatB [Fact p.Prime] (rows : Opt.Rows p) (w : ℕ → ZMod p) : Bool :=
  (w 0 == 1) && Opt.foldRange 0 rows.rows.size true fun ok j ↦
    ok && rows.rows[j]?.all fun q ↦ holdsB q w

theorem rowsSatB_iff [Fact p.Prime] {rows : Opt.Rows p} {w : ℕ → ZMod p} :
    rowsSatB rows w = true ↔ rows.Sat w := by
  rw [rowsSatB, Bool.and_eq_true, foldRange_and_iff, beq_iff_eq]
  simp only [Nat.zero_le, true_implies]
  refine and_congr Iff.rfl ⟨fun h q hq ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hq
    have := h j hj
    rw [Array.getElem?_eq_getElem hj, Option.all_some, holdsB, beq_iff_eq] at this
    exact this
  · rw [Array.getElem?_eq_getElem hj, Option.all_some, holdsB, beq_iff_eq]
    exact h _ (Array.getElem_mem hj)

/-- `CanonicalOver n`. -/
def canonicalB [Fact p.Prime] (n : ℕ) (a : Coefficients p) : Bool :=
  decide (a.Pairwise fun x y ↦ x.1 < y.1) && decide (∀ t ∈ a, t.1 < n ∧ t.2 ≠ 0)

theorem canonicalB_iff [Fact p.Prime] {n : ℕ} {a : Coefficients p} :
    canonicalB n a = true ↔ CanonicalOver n a := by
  simp [canonicalB, CanonicalOver, SortedCoeffs]

/-- `Opt.Rows.WF`, row by row. -/
def rowsWFB [Fact p.Prime] (rows : Opt.Rows p) : Bool :=
  decide (rows.numInputs < rows.numWires) && Opt.foldRange 0 rows.rows.size true fun ok j ↦
    ok && rows.rows[j]?.all fun q ↦
      canonicalB rows.numWires q.A && canonicalB rows.numWires q.B && canonicalB rows.numWires q.C

theorem rowsWFB_iff [Fact p.Prime] {rows : Opt.Rows p} : rowsWFB rows = true ↔ rows.WF := by
  rw [rowsWFB, Bool.and_eq_true, foldRange_and_iff, decide_eq_true_iff]
  simp only [Nat.zero_le, true_implies]
  refine and_congr Iff.rfl ⟨fun h q hq ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hq
    have := h j hj
    simp only [Array.getElem?_eq_getElem hj, Option.all_some, Bool.and_eq_true,
      canonicalB_iff] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · simp only [Array.getElem?_eq_getElem hj, Option.all_some, Bool.and_eq_true, canonicalB_iff]
    have := h _ (Array.getElem_mem hj)
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- A run that succeeds is `.ok` of its value. -/
theorem eq_ok_getD {ε α : Type} [Inhabited α] {e : Except ε α} (h : e.isOk = true) :
    e = .ok (e.toOption.getD default) := by
  cases e with
  | error => simp [Except.isOk, Except.toBool] at h
  | ok a => rfl

/-! ### Tiny programs over two inputs -/

/-- `x · y = 1`. -/
def productOne : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let one ← liftM (mkConstant (p := 7) 1)
  Clap.eq0 (← (← x * y) - one)

/-- `s = x · x` shared, then `s · x = y`. -/
def shareCube : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let s ← Clap.share (← x * x)
  Clap.eq0 (← (← s * x) - y)

/-- `isZero x = y`. -/
def isZeroEq : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let z ← Clap.isZero x
  Clap.eq0 (← z - y)

/-- Bit 1 of `num2bits 2 x` is `y`. -/
def bitEq : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let b ← Clap.num2bits 2 x
  Clap.eq0 (← b[1] - y)

/-- `x + y` read by a share and by an isZero, whose outputs multiply to 0. -/
def sharedNode : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let n ← x + y
  let s ← Clap.share n
  let z ← Clap.isZero n
  Clap.eq0 (← s * z)

/-- `num2bits 1 x` and `num2bits 2 x`, whose bits `overlap` shares. -/
def twoBits : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let _ ← Clap.num2bits 1 x
  let _ ← Clap.num2bits 2 x

/-- `num2bits 0 x` and `num2bits 1 x`, which the model accepts only at x = 0. -/
def zeroBits : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let _ ← Clap.num2bits 0 x
  let _ ← Clap.num2bits 1 x

/-- `prog` as an allocated program on two inputs. -/
def tiny (prog : ClapM 7 Unit) : AllocatedProgram 7 := ⟨Unit, fun _ ↦ prog, 2, pure ()⟩

/-! ### Every statement's hypotheses hold together on an example -/

/-- `shareCube`, compiled with every pass, at x = 2 and y = 2³ = 1. -/
def ex : AllocatedProgram 7 := tiny shareCube

def exPasses : Opt.Passes := Opt.all
def exCircuit : Circuit := ex.getCircuit.1
def exσ : HashConsSt 7 := ex.getCircuit.2
def exCs : ConstraintSystem 7 := exCircuit.toCs exσ 2
def exNumVars : ℕ := exCircuit.numVars 2
def exX : Vector (ZMod 7) 2 := #v[2, 1]
def exT : Array (ZMod 7) := honestTrace exCircuit exσ exX.toArray
def exBase : Array (NormalQuadratic 7) :=
  (lowerRows (Opt.runCs exPasses exCs).1 1 1 exNumVars).toOption.getD default
def exRows : Opt.Rows 7 := ⟨exNumVars + 1, 1 + 1, exBase⟩
def exOut : Opt.Rows 7 × Opt.RowsOrigin := Opt.runRows exPasses exCircuit exCs.σ exRows
def exR : R1CSv1 :=
  (rowsToR1CS exOut.1.rows 1 1 exOut.1.numWires exOut.2.wire (exNumVars + 1)).toOption.getD default
def exWt : Witness := (Compilation.toWtns ⟨exR, exNumVars⟩ exT).toOption.getD default
def exValues : Array (ZMod 7) := ((exCircuit.toWg exσ 2).run? exX).toOption.getD default
def exCompiled : R1CSv1 := (compile ex.toClapM 1 1 exPasses).toOption.getD default
def exRun : R1CSv1 × Witness :=
  (compileWithWitness ex.toClapM (exX.take 1).toArray (exX.drop 1).toArray exPasses).toOption.getD
    default

theorem exReads : exCircuit.ReadsAllocated exσ 2 := readsAllocatedB_iff.mp (by native_decide)
theorem exModel : [traceStore exX.toArray, exσ, 2|exCircuit]ₑ.constraints :=
  modelB_iff.mp (by native_decide)
theorem exLowers : Lowers exPasses exCircuit exCs 1 1 exNumVars exBase exOut exR :=
  ⟨eq_ok_getD (by native_decide), rfl, eq_ok_getD (by native_decide)⟩

-- S0, `runProgram_toClapM`: the program of `ex` runs to the circuit and heap of `getCircuit`.
example : (runProgram ex.toClapM ex.numAlloc).1.size == exCircuit.size &&
    (runProgram ex.toClapM ex.numAlloc).2.1.size == exσ.size := by native_decide
-- S0, `compile_eq_ok_iff` and `compileWithWitness_eq_ok_iff`.
example : runProgram ex.toClapM (1 + 1) = (ex.toClapM.getCircuit 2 {},
    ex.toClapM.getHashConsState 2 {}, (ex.toClapM.getCircuit 2 {}).toCs
      (ex.toClapM.getHashConsState 2 {}) 2) := runProgram_eq _ _
example : firstUnallocatedRead exCircuit exσ (1 + 1) = none ∧
    ∃ base out, Lowers exPasses exCircuit exCs 1 1 exNumVars base out exR :=
  ⟨by native_decide, _, _, exLowers⟩
example : (exCircuit.toWg exσ 2).run? exX = .ok exValues ∧
    Compilation.toWtns ⟨exR, exNumVars⟩ exT = .ok exWt ∧
    firstFailingQuadratic exBase (fullWires exT) = none :=
  ⟨eq_ok_getD (by native_decide), eq_ok_getD (by native_decide), by native_decide⟩
-- S0, `checkOutput_ok`.
example : checkOutput exRun.1 exRun.2 = .ok () := eq_ok_getD (by native_decide)
-- S0, `firstUnallocatedRead_eq_none_iff` agrees with the mirror on programs that pass and fail.
example : [(Test.R1CS.Pipeline.readsPastHeap, 1), (Test.R1CS.Pipeline.readsLaterSlot, 1),
    (Test.R1CS.Pipeline.readsLaterSlot, 3), (Test.R1CS.Pipeline.sharedProgram, 3),
    (Test.R1CS.Pipeline.chainProgram, 3), (shareCube, 2)].all fun (prog, n) ↦
      let circuit := prog.getCircuit n {}
      let σ := prog.getHashConsState n {}
      (firstUnallocatedRead circuit σ n).isNone == readsAllocatedB circuit σ n := by
  native_decide
example : [(Test.R1CS.Pipeline.readsPastHeap, 1), (Test.R1CS.Pipeline.readsLaterSlot, 1)].all
    fun (prog, n) ↦ !readsAllocatedB (prog.getCircuit n {}) (prog.getHashConsState n {}) n := by
  native_decide
-- S0, `foldIdx_eq`.
example : Opt.foldIdx #[3, 5, 7] 0 (fun acc a i ↦ acc + a * (i + 1)) =
    [3, 5, 7].zipIdx.foldl (fun acc (a, i) ↦ acc + a * (i + 1)) 0 := by native_decide

-- S2, `toCs_sound`, `toCs_complete` and `toCs_varsBelow`.
example : exCircuit.ReadsAllocated exσ 2 ∧ exT.size = exCircuit.numVars 2 ∧
    (∀ i (hi : i < 2), exT[i]? = some exX[i]) ∧ exCs.Sat exT :=
  ⟨exReads, by native_decide, by native_decide, runSpec_iff.mp (by native_decide)⟩
example : exCircuit.ReadsAllocated exσ 2 ∧
    [traceStore exX.toArray, exσ, 2|exCircuit]ₑ.constraints :=
  ⟨exReads, exModel⟩
-- S2, `eval_remapVars` with offsets that move nothing.
example : ∀ x ∈ ⦃4, exσ⦄.varSet, (traceStore exT)[x]? =
    (traceStore exT)[if x < 2 then x else 2 + (fun d ↦ d) (x - 2)]? := fun x _ ↦ by
  congr 1
  split
  · rfl
  · dsimp only
    omega

-- S3, `toWg_run?` and `run?_inputs`.
example : exCircuit.ReadsAllocated exσ 2 ∧ (exCircuit.toWg exσ 2).run? exX = .ok exValues :=
  ⟨exReads, eq_ok_getD (by native_decide)⟩

-- S4, `cfold_sat`.
example : exCs.VarsBelow exT.size := varsBelowCsB_iff.mp (by native_decide)

-- S5, `lowerRows_sat` and `lowerRows_wf`.
example : lowerRows (Opt.runCs exPasses exCs).1 1 1 exNumVars = .ok exBase :=
  eq_ok_getD (by native_decide)

-- S6, the four records, on the lowered rows and on the rows each pass gives the next.
example : exCircuit.ReadsAllocated exσ 2 ∧ exRows.WF ∧ exRows.numInputs = 2 ∧
    exRows.numWires = exCircuit.numVars 2 + 1 :=
  ⟨exReads, rowsWFB_iff.mp (by native_decide), rfl, rfl⟩
example : (Opt.UnionFind.run exCircuit exCs.σ exRows).1.WF ∧
    (Opt.Duplicates.run (Opt.UnionFind.run exCircuit exCs.σ exRows).1).1.WF ∧ exOut.1.WF :=
  ⟨rowsWFB_iff.mp (by native_decide), rowsWFB_iff.mp (by native_decide),
    rowsWFB_iff.mp (by native_decide)⟩
-- S6, the honest witness of the circuit.
example : Honest exCircuit exσ 2 (fullWires exT) := ⟨exX, exModel, rfl⟩

/-- `zeroBits` at x = 1, which the model rejects, with the one row that bit 0 of `num2bits 1 x`
is 1. -/
def zb : AllocatedProgram 7 := tiny zeroBits
def zbCircuit : Circuit := zb.getCircuit.1
def zbσ : HashConsSt 7 := zb.getCircuit.2
def zbX : Vector (ZMod 7) 2 := #v[1, 0]
def zbT : Array (ZMod 7) := honestTrace zbCircuit zbσ zbX.toArray
def zbRows : Opt.Rows 7 :=
  ⟨zbCircuit.numVars 2 + 1, 2, #[⟨[(zbCircuit.numVars 2, 1)], [(0, 1)], [(0, 1)]⟩]⟩
def zbOut : Opt.Rows 7 × Opt.RowsOrigin :=
  Opt.UnionFind.run zbCircuit (zbCircuit.toCs zbσ 2).σ zbRows

-- D30, the honest trace of an input that the model rejects. The other hypotheses of
-- `unionFind_pass` hold, and unionFind's output row is 0 = 1.
example : modelB zbCircuit (traceStore zbX.toArray) zbσ 2 = false ∧
    readsAllocatedB zbCircuit zbσ 2 = true ∧ rowsWFB zbRows = true ∧
    rowsSatB zbRows (fullWires zbT) = true ∧
    rowsSatB zbOut.1 (fullWires zbT ∘ zbOut.2.wire) = false := by
  native_decide

-- S7, `rowsToR1CS_sat`, `rowsToR1CS_header`, `toWtns_ok` and `firstFailingRow_eq_none_iff`.
example : rowsToR1CS exOut.1.rows 1 1 exOut.1.numWires exOut.2.wire (exNumVars + 1) = .ok exR ∧
    exR.wireToLabelMap = Serialize.arrayOfFn exOut.1.numWires (UInt64.ofNat ∘ exOut.2.wire) ∧
    (∀ j < exOut.1.numWires, exOut.2.wire j < UInt64.size) ∧
    Compilation.toWtns ⟨exR, exNumVars⟩ exT = .ok exWt ∧
    exR.header.prime = 7 ∧ exWt.elements[0]? = some 1 :=
  ⟨eq_ok_getD (by native_decide), by native_decide, by native_decide,
    eq_ok_getD (by native_decide), by native_decide, by native_decide⟩

-- The compiler theorems.
example : 1 + 1 = ex.numAlloc := rfl
example : compile ex.toClapM 1 1 exPasses = .ok exCompiled := eq_ok_getD (by native_decide)
example : exCompiled.Sat (wireValue 7 exRun.2) := satB_iff.mp (by native_decide)
example : ex.getConstraints exX := by
  have h := (getConstraintsB_iff (ap := ex) (x := exX)).mp (by native_decide)
  with_reducible exact h
example : compileWithWitness ex.toClapM (exX.take 1).toArray (exX.drop 1).toArray exPasses =
    .ok exRun := eq_ok_getD (by native_decide)
example : exRun.1.header.prime = 7 := by native_decide
example : checkOutput exRun.1 exRun.2 = .ok () := eq_ok_getD (by native_decide)

/-! ### Exhaustive checks on the tiny programs -/

/-- Assignment `k` of the wires `1 … m - 1`, with ONE at wire 0 and 0 past them. -/
def wiresAt (m k i : ℕ) : ZMod 7 :=
  if i = 0 then 1 else if i < m then ((k / 7 ^ (i - 1) % 7 : ℕ) : ZMod 7) else 0

/-- The inputs on wires 1 and 2. -/
def inputsOf (w : ℕ → ZMod 7) : Vector (ZMod 7) 2 := Vector.ofFn fun i ↦ w (i + 1)

/-- Each ClapM variable has the value of its trace slot. -/
def varsAgreeB (circuit : Circuit) (σ : HashConsSt 7) (x : Vector (ZMod 7) 2)
    (T : Array (ZMod 7)) : Bool :=
  let st := [traceStore x.toArray, σ, 2|circuit]ₑ
  Opt.foldRange 0 (2 + Circuit.numAllocStep circuit) true fun ok v ↦
    ok && (st.varStore[v]? == T[varSlot circuit 2 v]?)

/-- What the checks of a program find. -/
structure Found where
  /-- Every wire vector that satisfies the R1CS satisfies the model at its inputs. -/
  sound : Bool
  /-- The model holds exactly when `compileWithWitness` succeeds, with a witness that satisfies
  the R1CS and carries the inputs. -/
  complete : Bool
  /-- The shapes of S2, S3, S5 and S7 hold. -/
  shapes : Bool
  /-- The wire vectors that satisfy the R1CS. -/
  sat : ℕ
  /-- The input vectors that satisfy the model. -/
  accepted : ℕ
  deriving BEq, Repr

/-- Whether every check passed, and the two counts. -/
def Found.summary (f : Found) : Bool × ℕ × ℕ :=
  (f.sound && f.complete && f.shapes, f.sat, f.accepted)

/-- The checks of `prog` on one public and one private input, against its R1CS changed by
`mutate`. -/
def check (prog : ClapM 7 Unit) (passes : Opt.Passes) (mutate : R1CSv1 → R1CSv1 := id) : Found :=
  let ap := tiny prog
  let (circuit, σ, cs) := runProgram ap.toClapM 2
  let numVars := circuit.numVars 2
  let cs' := (Opt.runCs passes cs).1
  let base := (lowerRows cs' 1 1 numVars).toOption.getD #[]
  let out := Opt.runRows passes circuit cs.σ ⟨numVars + 1, 2, base⟩
  match compile ap.toClapM 1 1 passes with
  | .error _ => ⟨false, false, false, 0, 0⟩
  | .ok r₀ =>
    let r := mutate r₀
    let m := r.header.nWires.toNat
    let (sound, s7, sat) := Opt.foldRange 0 (7 ^ (m - 1)) (true, true, 0) fun (ok, s7, n) k ↦
      let w := wiresAt m k
      let s := satB r w
      (ok && (!s || getConstraintsB ap (inputsOf w)), s7 && (s == rowsSatB out.1 w),
        if s then n + 1 else n)
    let s25 := Opt.foldRange 0 (7 ^ numVars) true fun ok k ↦
      let w := wiresAt (numVars + 1) k
      let T := traceOfWires w numVars
      let x := inputsOf w
      ok && (rowsSatB ⟨numVars + 1, 2, base⟩ w == cs'.runSpec T) &&
        (!cs.runSpec T || modelB circuit (traceStore x.toArray) σ 2 && varsAgreeB circuit σ x T)
    let (complete, s23, accepted) := Opt.foldRange 0 49 (true, true, 0) fun (ok, s, n) k ↦
      let x := inputsOf (wiresAt 3 k)
      let good := getConstraintsB ap x
      let T := honestTrace circuit σ x.toArray
      let s := s && ((circuit.toWg σ 2).run? x).toOption == some T && (!good || cs.runSpec T)
      let ok := ok && match compileWithWitness ap.toClapM (x.take 1).toArray (x.drop 1).toArray
          passes with
        | .ok (r', wt) => good && r' == r₀ && satB r (wireValue 7 wt) &&
            wireValue 7 wt 1 == x[0] && wireValue 7 wt 2 == x[1]
        | .error _ => !good
      (ok, s, if good then n + 1 else n)
    ⟨sound, complete, s7 && s25 && s23, sat, accepted⟩

-- Every check passes, with the satisfying wire vectors and the accepted inputs.
example : [productOne, shareCube, isZeroEq, bitEq, sharedNode, twoBits].map
    (fun prog ↦ ((check prog {}).summary, (check prog Opt.all).summary)) =
    [((true, 6, 6), (true, 6, 6)), ((true, 7, 7), (true, 7, 7)), ((true, 13, 7), (true, 13, 7)),
      ((true, 4, 4), (true, 4, 4)), ((true, 91, 49), (true, 91, 49)),
      ((true, 14, 14), (true, 14, 14))] := by
  native_decide

-- An isZero of the product `x · y` needs a share of the product at the isZero.
example : ((compile (tiny (do
    let x ← liftM (mkVar (p := 7) 0)
    let y ← liftM (mkVar (p := 7) 1)
    let n ← x * y
    let s ← Clap.share n
    let z ← Clap.isZero n
    Clap.eq0 (← s * z))).toClapM 1 1).toOption.isNone) = true := by
  native_decide

/-! ### fpmul of one limb of one bit at p = 67 -/

local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- One fpmul of width 1 and one limb on the three inputs. -/
def fpmulOne : ClapM 67 Unit := do
  let a ← liftM (mkVar (p := 67) 0)
  let b ← liftM (mkVar (p := 67) 1)
  let m ← liftM (mkVar (p := 67) 2)
  discard (Clap.fpmul 1 1 #v[a] #v[b] #v[m])

def fpmulAp : AllocatedProgram 67 := ⟨Unit, fun _ ↦ fpmulOne, 3, pure ()⟩

/-- Completeness on the inputs in `{0,…,3}³` and soundness on each change of one wire of each
honest witness, with the accepted inputs and the changes that still satisfy the R1CS. -/
def fpmulProbe (passes : Opt.Passes) : Bool × ℕ × ℕ :=
  match compile fpmulAp.toClapM 3 0 passes with
  | .error _ => (false, 0, 0)
  | .ok r =>
    let m := r.header.nWires.toNat
    Opt.foldRange 0 64 (true, 0, 0) fun (ok, acc, survived) k ↦
      let x : Vector (ZMod 67) 3 :=
        #v[((k % 4 : ℕ) : ZMod 67), ((k / 4 % 4 : ℕ) : ZMod 67), ((k / 16 : ℕ) : ZMod 67)]
      let good := getConstraintsB fpmulAp x
      match compileWithWitness fpmulAp.toClapM x.toArray #[] passes with
      | .error _ => (ok && !good, acc, survived)
      | .ok (r', wt) =>
        let w := wireValue 67 wt
        let ok := ok && good && r' == r && satB r w && w 1 == x[0] && w 2 == x[1] && w 3 == x[2]
        let (ok, survived) := Opt.foldRange 1 m (ok, survived) fun (ok, s) j ↦
          Opt.foldRange 0 67 (ok, s) fun (ok, s) v ↦
            let w' := Function.update w j (v : ZMod 67)
            if w' j == w j || !satB r w' then (ok, s)
            else (ok && getConstraintsB fpmulAp (Vector.ofFn fun i : Fin 3 ↦ w' (i + 1)), s + 1)
        (ok, acc + 1, survived)

/-! ### Planted bugs -/

/-- Row 0's first term with the other sign, in the first side that has a term. -/
def flipSign (r : R1CSv1) : R1CSv1 :=
  match r.constraints[0]? with
  | none => r
  | some c =>
    let flip (ts : Array (UInt32 × ℕ)) : Array (UInt32 × ℕ) :=
      match ts[0]? with
      | some (i, v) => ts.set! 0 (i, r.header.prime - v)
      | none => ts
    let c := if !c.termsA.isEmpty then { c with termsA := flip c.termsA }
      else if !c.termsB.isEmpty then { c with termsB := flip c.termsB }
      else { c with termsC := flip c.termsC }
    { r with constraints := r.constraints.set! 0 c }

/-- The last row dropped. -/
def dropRow (r : R1CSv1) : R1CSv1 :=
  { r with constraints := r.constraints.pop, header.mConstraints := r.header.mConstraints - 1 }

/-- Input wire 1 read as wire 2 in every row. -/
def moveInput (r : R1CSv1) : R1CSv1 :=
  let mv (ts : Array (UInt32 × ℕ)) : Array (UInt32 × ℕ) :=
    ts.map fun (i, c) ↦ (if i == 1 then 2 else i, c)
  { r with constraints := r.constraints.map fun c ↦
      { c with termsA := mv c.termsA, termsB := mv c.termsB, termsC := mv c.termsC } }

-- Four inputs pass. With the passes four changes of one wire still satisfy the R1CS, each at
-- inputs the model accepts.
example : fpmulProbe {} = (true, 4, 0) ∧ fpmulProbe Opt.all = (true, 4, 4) := by native_decide

-- Soundness catches each bug, completeness the flipped sign and the moved input, and the S7
-- shape each.
example : [flipSign, dropRow, moveInput].map (fun bug ↦
      [{}, Opt.all].map fun passes ↦
        let f := check shareCube passes bug
        (f.sound, f.complete, f.shapes)) =
    [[(false, false, false), (false, false, false)], [(false, true, false), (false, true, false)],
      [(false, false, false), (false, false, false)]] := by
  native_decide

/-! ### The interface with Lang -/

open Clap.Lang in
/-- A witness of the R1CS of `rangeCheckedLessThanProgram` has its inputs in range and in order. -/
theorem rangeCheckedLessThan_r1cs {p : ℕ} [Fact p.Prime] {w : ℕ} (hw : lessThan.OffsetFits p w)
    [inst : HasTrace (rangeCheckedLessThanProgram (p := p) w).toClapM] {passes : Opt.Passes}
    {r : R1CSv1} (hc : compile (rangeCheckedLessThanProgram (p := p) w).toClapM 2 0 passes = .ok r)
    {v : ℕ → ZMod p} (hv : r.Sat v) :
    (v 1).val < 2 ^ w ∧ (v 2).val < 2 ^ w ∧ (v 1).val < (v 2).val := by
  haveI : p.AtLeastTwo := ⟨(Fact.out : p.Prime).two_le⟩
  -- On the concrete program, `compile_sound` and `getConstraints` unify only slowly, by running
  -- the program, so the program is generalized and the last check is reducible.
  have hs : (rangeCheckedLessThanProgram (p := p) w).getConstraints
      (Vector.ofFn fun i ↦ v (↑i + 1)) := by
    generalize hap : rangeCheckedLessThanProgram (p := p) w = ap at inst hc ⊢
    exact compile_sound (by rw [← hap]; rfl) hc hv
  have h := (rangeCheckedLessThanProgram.getConstraints_iff hw
    (input := (Vector.ofFn fun i ↦ v (↑i + 1) :
      Vector (ZMod p) (rangeCheckedLessThanProgram (p := p) w).numAlloc))).mp
    (by with_reducible exact hs)
  simp only [rangeCheckedLessThanProgram] at h
  simpa using h

open Clap.Lang in
/-- The public inputs that the R1CS of `rangeCheckedLessThanProgram` accepts are in range and in
order. -/
theorem rangeCheckedLessThan_accepts {p : ℕ} [Fact p.Prime] {w : ℕ}
    (hw : lessThan.OffsetFits p w)
    [inst : HasTrace (rangeCheckedLessThanProgram (p := p) w).toClapM]
    {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile (rangeCheckedLessThanProgram (p := p) w).toClapM 2 0 passes = .ok r)
    {pub : ℕ → ZMod p} (ha : r.Accepts pub) :
    (pub 0).val < 2 ^ w ∧ (pub 1).val < 2 ^ w ∧ (pub 0).val < (pub 1).val := by
  obtain ⟨v, hv, hpub⟩ := ha
  have h : (v 1).val < 2 ^ w ∧ (v 2).val < 2 ^ w ∧ (v 1).val < (v 2).val := by
    with_reducible exact rangeCheckedLessThan_r1cs hw hc hv
  generalize (rangeCheckedLessThanProgram (p := p) w).toClapM = prog at inst hc
  obtain ⟨-, hout, hin, -⟩ := compile_header hc
  have hn : r.header.nPubOut.toNat + r.header.nPubIn.toNat = 2 := by
    rw [hout, hin]
    simp
  have h₀ : v 1 = pub 0 := hpub 0 (by omega)
  have h₁ : v 2 = pub 1 := hpub 1 (by omega)
  rwa [h₀, h₁] at h

end Clap.Test.SoundComplete.Compile
