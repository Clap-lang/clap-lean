import Clap.Compiler.Compile
import Clap.Util.Primes
import Clap.Test.R1CS.Pipeline
import Clap.Lang.Core.F.conditionalSwap
import Clap.Lang.Core.FB.assertBool
import Clap.Lang.Core.FB.and
import Clap.Lang.Core.FB.or
import Clap.Lang.Core.FB.xor
import Clap.Lang.Core.FB.not
import Clap.Lang.Core.FB.conditionallyAssert
import Clap.Lang.Core.FB.eq
import Clap.Lang.Core.FB.ofBool
import Clap.Lang.Core.FB.assert
import Clap.Lang.Core.FUnit.assert_range
import Clap.Lang.Core.F.lessThan
import Clap.Lang.Data.FArray.OneHotRaw
import Clap.Lang.Data.FArray.xorScan

/-!
# Optimization passes

`cfold` on small systems, and `unionFind`, `duplicates`, `freeRows` and `compact` on small
programs, over `ZMod 7`.
-/

namespace Clap.Test.R1CS.Opt

open HashConsM
open Clap.ConstraintSystem
open Clap.Opt
open Clap.Test.R1CS.Pipeline

/-- Only `cfold`. -/
def onlyCfold : Passes := { cfold := true }

def foldedOf (inputs : Array TestExpr) : List String :=
  let (cs, _) := Cfold.run (sourceOf inputs)
  cs.eq0s.toList.map (renderExpr cs.σ)

/-! ## Folded expressions -/

example : foldedOf #[(x + (1 + 2)) * 1] == ["v0 + 3"] := by native_decide
example : foldedOf #[0 * x, x * 0, x - 0, 0 + x, x + 0, 1 * x, x * 1] ==
    ["0", "0", "v0", "v0", "v0", "v0", "v0"] := by native_decide
-- The old pass dropped the folds below a node it kept.
example : foldedOf #[(x * (1 + 1)) + y] == ["v0 * 2 + v1"] := by native_decide
-- `0 - e` has no node for `-e`, and `3 - 5 = -2`.
example : foldedOf #[0 - x, 3 - 5] == ["0 - v0", "-2"] := by native_decide
-- `2 * 4 = 1` modulo 7.
example : foldedOf #[(1 + 1) * (2 + 2) * x * y] == ["v0 * v1"] := by native_decide
-- Folded assertions that meet share one node.
example : (Cfold.run (sourceOf #[x * y - z, (x * y) * 1 - z * (0 + 1)])).1.eq0s.toList.eraseDups.length
    == 1 := by native_decide

/-! ## The input heap is kept -/

def corpus : Array TestExpr := #[
  x * y - z, x + (y - z), (x * y) * z, x * y + y * z, (x * y - z) * x, (x * y - z) * (y * z - x),
  0 * ((x * y) * z), ((x * y) * z) * 0, (x * y) - (x * y), (x * y) * (x * y) - z,
  (x + (1 + 2)) * 1, (x * (1 + 1)) + y, 0 - x, 3 - 5, (1 + 1) * (2 + 2) * x * y,
  (1 + 2) * (3 - 3) + 4 * 2, (x * y) * 1 - z * (0 + 1), x * 0 + y * 1 - (z + 0),
  (x * y) * (z * 0 + 1), 1 * (x * (y * 1)) - 0 * z, 2 * x * 3 - 6 * x, (x - x) * (y * z) - 1]

-- The input heap is a prefix of the folded one, and unfolded assertions keep their refs.
example : let cs := sourceOf corpus
    cs.σ.exprs.isPrefixOf (Cfold.run cs).1.σ.exprs := by native_decide
example : (Cfold.run (sourceOf #[x * y - z, x + (y - z)])).1.eq0s ==
    (sourceOf #[x * y - z, x + (y - z)]).eq0s := by native_decide

/-! ## Every foldable node is folded -/

example : !Cfold.isNormal (sourceOf corpus) := by native_decide
example : Cfold.isNormal (Cfold.run (sourceOf corpus)).1 := by native_decide
-- A closed assertion becomes one constant node.
example : let cs := (Cfold.run (sourceOf #[(1 + 2) * (3 - 3) + 4 * 2, 5 - 5, (2 * 3 + 1) * x])).1
    cs.eq0s.toList.map (cs.σ.exprs[·]?) == [some (.c 1), some (.c 0), some (.c 0)] := by
  native_decide

/-! ## Meaning is kept -/

/-- Every trace of three slots over `ZMod 7`. -/
def traces : List (Array (ZMod 7)) := Id.run do
  let mut out := []
  for a in List.range 7 do
    for b in List.range 7 do
      for c in List.range 7 do
        out := #[(a : ZMod 7), b, c] :: out
  return out

-- The folded system accepts the same traces.
example : corpus.all fun e ↦
    let cs := sourceOf #[e]
    let out := (Cfold.run cs).1
    traces.all fun values ↦ out.runSpec values == cs.runSpec values := by
  native_decide

-- A trace without slot 5 rejects `0 * v5` before the fold and accepts it after.
example : (sourceOf #[0 * v]).runSpec #[1, 2, 3] == false := by native_decide
example : (Cfold.run (sourceOf #[0 * v])).1.runSpec #[1, 2, 3] == true := by native_decide

/-! ## Lowering -/

/-- The R1CS rows of a system over three slots. -/
def rowsOf (cs : ConstraintSystem 7) : Option (Array Serialize.Constraint) :=
  (cs.lowerRows 3 0 3).toOption.map (·.map quadraticToConstraint)

-- A system that lowers without the fold lowers to the same rows with it.
example : corpus.all fun e ↦
    let cs := sourceOf #[e]
    (rowsOf cs).all (some · == rowsOf (Cfold.run cs).1) := by native_decide

-- The lowering reports the sites under a factor `0`, the folded node is `0`.
example : (rowsOf (sourceOf #[0 * ((x * y) * z)])).isNone := by native_decide
example : (rowsOf (Cfold.run (sourceOf #[0 * ((x * y) * z)])).1).isSome := by native_decide

/-! ## Unusual systems -/

-- A root outside the heap keeps the system, so the lowering still names that root.
example : let cs := sourceOf #[(x * y) * (1 + 1)]
    let bad : ConstraintSystem 7 := ⟨cs.eq0s.push cs.σ.size, cs.σ⟩
    (Cfold.run bad).1.eq0s == bad.eq0s && (rowsOf (Cfold.run bad).1).isNone := by
  native_decide

/-- `v0 * v0` twice. -/
def dupProducts : HashConsSt 7 :=
  HashConsSt.ofExprs #[.v 0, .binary_op 0 0 .mul, .binary_op 0 0 .mul] (by decide)

-- A node whose operands do not fold keeps its ref, even when the heap holds an equal node.
example : (Cfold.run ⟨#[1, 2], dupProducts⟩).1.eq0s == #[1, 2] := by native_decide

/-! ## `compile` with passes -/

-- The messages of programs that cfold does not change.
example : compiledMessage cubicProgram onlyCfold == compiledMessage cubicProgram {} := by
  native_decide
example : compiledMessage plainCubicProgram onlyCfold == compiledMessage plainCubicProgram {} := by
  native_decide
example : compiledMessage dotProgram onlyCfold == compiledMessage dotProgram {} := by native_decide
example : compiledMessage sharedProgram onlyCfold == "ok" := by native_decide

/-- `compileWithWitness`, then `checkOutput` on its output. -/
def checkedWith {p : ℕ} [Fact (Nat.Prime p)] (program : ClapM p Unit) [HasTrace program]
    (pub prv : Array (ZMod p)) (passes : Passes) :
    Except String (Serialize.R1CSv1 × Serialize.Witness) := do
  let (r1cs, w) ← compileWithWitness program pub prv passes
  checkOutput r1cs w
  return (r1cs, w)

/-- R1CS rows and witness of `program` on `inputs`, or the message. -/
def compiledWith (program : ClapM 7 Unit) [HasTrace program] (passes : Passes)
    (inputs : Array (ZMod 7) := #[2, 3, 4]) :
    String × Option (Array Serialize.Constraint × Array Nat) :=
  match checkedWith program inputs #[] passes with
  | .ok (r1cs, w) => ("ok", some (r1cs.constraints, w.elements))
  | .error message => (message, none)

example : [compiledWith sharedProgram onlyCfold == compiledWith sharedProgram {},
    compiledWith dotSharedProgram onlyCfold == compiledWith dotSharedProgram {},
    compiledWith chainProgram onlyCfold == compiledWith chainProgram {},
    compiledWith mulThreeCaller onlyCfold == compiledWith mulThreeCaller {},
    compiledWith loopProgram onlyCfold == compiledWith loopProgram {},
    compiledWith bitsProgram onlyCfold == compiledWith bitsProgram {},
    compiledWith isZeroProgram onlyCfold == compiledWith isZeroProgram {},
    compiledWith isZeroSharedProgram onlyCfold == compiledWith isZeroSharedProgram {}].all id := by
  native_decide

-- A site at a folded node is shown at the line the user wrote, with a folded operand to share.
def foldedSiteLine : Nat := currentLine%
clap def foldedSiteProgram : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let z ← liftM (mkVar (p := 7) 2)
  let one ← liftM (mkConstant (p := 7) 1)
  let xy ← x * y
  let xy1 ← xy * one
  let xyz ← xy1 * z
  eq0 xyz

private def file : String := "Clap/Test/R1CS/Opt.lean"

example : let line := foldedSiteLine + 8
    compiledMessage foldedSiteProgram onlyCfold == lines ([needHeader 1,
      "• product with a quadratic factor: e6 := v0 * v1 * 1 * v2"] ++
      framed line 2 "foldedSiteProgram" "let xyz ← xy1 * z" (path := file) [
        s!"gate 0 (eq0) emitted at {file}:{line + 1}:2: eq0 xyz",
        s!"share e4 := v0 * v1, built at {file}:{line - 2}:2: let xy ← x * y"]) := by
  native_decide

/-! ## Union-find, droppers and compaction -/

private instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

def input (i : ℕ) : ClapM 7 (BoundRef 7) := liftM (mkVar (p := 7) i)
def lit (k : ZMod 7) : ClapM 7 (BoundRef 7) := liftM (mkConstant (p := 7) k)

/-- unionFind, duplicates and freeRows. -/
def rowsPasses : Passes := { unionFind := true, duplicates := true, freeRows := true }

/-- The rows passes, then compaction. -/
def compacted : Passes := { rowsPasses with compact := true }

/-- Rows, wires, labels and witness of `program` on `inputs` with `passes`. -/
def outputOf {p : ℕ} [Fact (Nat.Prime p)] (program : ClapM p Unit) [HasTrace program]
    (inputs : Array (ZMod p)) (passes : Passes) : Option (ℕ × ℕ × List ℕ × List ℕ) :=
  (checkedWith program inputs #[] passes).toOption.map fun (r, w) ↦
    (r.constraints.size, r.header.nWires.toNat, r.wireToLabelMap.toList.map (·.toNat),
      w.elements.toList)

/-- The wires the rows of `program` mention with `passes`. -/
def wiresIn (program : ClapM 7 Unit) [HasTrace program] (inputs : Array (ZMod 7))
    (passes : Passes) : List ℕ :=
  match checkedWith program inputs #[] passes with
  | .ok (r, _) => (r.constraints.toList.flatMap fun c ↦
      (c.termsA ++ c.termsB ++ c.termsC).toList.map (·.1.toNat)).eraseDups
  | .error _ => []

/-- The lines of a message after the first, which names the failing row. -/
def why (message : String) : List String :=
  (message.splitOn "\n").drop 1

/-- The circuit, the heap and the lowered rows of `program` over three inputs. -/
def loweredOf (program : ClapM 7 Unit) : Circuit × HashConsSt 7 × Rows 7 :=
  let circuit := circuitOf program
  let cs := constraintsOf program
  let numVars := circuit.numVars 3
  (circuit, cs.σ, ⟨numVars + 1, 3, (lowerRows cs 3 0 numVars).toOption.getD #[]⟩)

/-- The rows of `program` after `passes`. -/
def rowsWith (program : ClapM 7 Unit) (passes : Passes := compacted) : Rows 7 :=
  let (circuit, σ, rows) := loweredOf program
  (runRows passes circuit σ rows).1

/-- Rows and wires of `program` after `passes`. -/
def countsOf (program : ClapM 7 Unit) (passes : Passes := compacted) : ℕ × ℕ :=
  let out := rowsWith program passes
  (out.rows.size, out.numWires)

def rowsAfter (program : ClapM 7 Unit) (passes : Passes := compacted) : ℕ :=
  (countsOf program passes).1

/-- The forms the gates of `program` alone give the wires `ws`. -/
def gateForms (program : ClapM 7 Unit) (ws : List ℕ) : List (Coefficients 7) :=
  let (circuit, σ, rows) := loweredOf program
  let θ := (UnionFind.gateSweep circuit σ rows.numInputs ⟨.replicate rows.numWires none⟩).1
  ws.map θ.flatten.apply

/-- The forms unionFind gives the wires `ws` of `program`. -/
def formsOf (program : ClapM 7 Unit) (ws : List ℕ) : List (Coefficients 7) :=
  let (circuit, σ, rows) := loweredOf program
  ws.map (UnionFind.build circuit σ rows).apply

/-! ### Repeated gates -/

/-- Two copies of `isZero x` and of `num2bits 2 y`, shares that repeat once the copies are
replaced, and assertions on the copies. Holds at x = 0, y = 3, z = 3. -/
def repeatsProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let o1 ← isZero x
  let o2 ← isZero x
  let b1 ← num2bits 2 y
  let b2 ← num2bits 2 y
  let s1 ← share (← o1 * b1[0])
  let s2 ← share (← o2 * b2[0])
  eq0 (← s1 - s2)
  eq0 (← (← s2 * z) - y)

-- The second copy of each gate repeats the first, the shares only after the copies are replaced.
example : gateForms repeatsProgram [6, 7, 10, 11, 13] ==
    [[(4, 1)], [(5, 1)], [(8, 1)], [(9, 1)], [(12, 1)]] := by native_decide

-- The copies' rows go, and elimination puts the high bit in terms of the low bit. The witness is
-- kept, and compaction keeps ONE, the inputs, the first isZero, the low bit and the first share.
example : [outputOf repeatsProgram #[0, 3, 3] {}, outputOf repeatsProgram #[0, 3, 3] rowsPasses,
    outputOf repeatsProgram #[0, 3, 3] compacted] == [
    some (14, 14, List.range 14, [1, 0, 3, 3, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1]),
    some (6, 14, List.range 14, [1, 0, 3, 3, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1]),
    some (6, 8, [0, 1, 2, 3, 4, 5, 8, 12], [1, 0, 3, 3, 0, 1, 1, 1])] := by
  native_decide

-- The copies' wires are in no row.
example : let wires := wiresIn repeatsProgram #[0, 3, 3] rowsPasses
    [6, 7, 10, 11, 13].all (!wires.contains ·) := by
  native_decide

-- cfold first changes nothing.
example : outputOf repeatsProgram #[0, 3, 3] Opt.all ==
    outputOf repeatsProgram #[0, 3, 3] compacted := by
  native_decide

/-! ### Constant operands -/

/-- Gates on constants and rows that read their values. Holds at x = 4. -/
def constantsProgram : ClapM 7 Unit := do
  let x ← input 0
  let o ← isZero (← lit 3)
  let bits ← num2bits 2 (← lit 3)
  let s ← share (← lit 2)
  let t ← share (← x * bits[0])
  eq0 (← (← o + s) - (← lit 2))
  eq0 (← t - x)
  eq0 (← (← x * bits[1]) - (← lit 4))

-- The isZero, num2bits and share on constants become their values, the inverse of 3 being 5.
example : gateForms constantsProgram [4, 5, 6, 7, 8] ==
    [[(0, 5)], [], [(0, 1)], [(0, 1)], [(0, 2)]] := by native_decide
-- The share of x times bit 0 becomes x, and only x = 4 is left.
example : formsOf constantsProgram [9] == [[(1, 1)]] &&
    outputOf constantsProgram #[4, 0, 0] compacted == some (1, 4, [0, 1, 2, 3], [1, 4, 0, 0]) := by
  native_decide

/-- `fpmul 4 2` on constant limbs and an assertion that its first limb is the input. -/
def constantFpmulProgram : ClapM 65537 Unit := do
  let x ← liftM (mkVar (p := 65537) 0)
  let lit (k : ZMod 65537) : ClapM 65537 (BoundRef 65537) := liftM (mkConstant (p := 65537) k)
  let r ← fpmul 4 2 #v[← lit 8, ← lit 12] #v[← lit 6, ← lit 9] #v[← lit 11, ← lit 15]
  eq0 (← r[0] - x)

-- The witness step computes the fpmul on constants, and its 94 rows go.
example : outputOf constantFpmulProgram #[3] compacted == some (1, 2, [0, 1], [1, 3]) := by
  native_decide

/-- The same fpmul with `0` and `1` on the heap before its limbs. -/
def constantFpmulAfterLits : ClapM 65537 Unit := do
  let x ← liftM (mkVar (p := 65537) 0)
  let lit (k : ZMod 65537) : ClapM 65537 (BoundRef 65537) := liftM (mkConstant (p := 65537) k)
  let _ ← lit 0
  let _ ← lit 1
  let r ← fpmul 4 2 #v[← lit 8, ← lit 12] #v[← lit 6, ← lit 9] #v[← lit 11, ← lit 15]
  eq0 (← r[0] - x)

-- The constants the fpmul step makes below its limbs hold their values too.
example : outputOf constantFpmulAfterLits #[3] compacted == some (1, 2, [0, 1], [1, 3]) := by
  native_decide

/-- A range check of a constant out of range and a false assertion on a constant. -/
def closedFalseProgram : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 2 (← lit 5)
  eq0 (← lit 3)
  eq0 (← x - (← lit 1))

-- One false row on constants stays, so the R1CS accepts no input.
example : (compile closedFalseProgram 3 0 compacted).toOption.map (·.constraints.size) ==
    some 2 := by
  native_decide
example : why (witnessError closedFalseProgram #[1, 0, 0] #[] compacted) ==
    why (witnessError closedFalseProgram #[1, 0, 0] #[]) := by native_decide

/-! ### Row equalities -/

/-- Two shares asserted equal, a share asserted to be a constant, and a row on both. Holds at
x = 0, y = 3, z = 0. -/
def rowEqualityProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s ← share (← x * y)
  let t ← share (← x * z)
  eq0 (← s - t)
  let u ← share (← x + y)
  eq0 (← u - (← lit 3))
  eq0 (← (← s * u) - z)

-- t is s and u is 3, then the last row is an equality and s is z / 3.
example : formsOf rowEqualityProgram [4, 5, 6] == [[(3, 5)], [(3, 5)], [(0, 3)]] &&
    (outputOf rowEqualityProgram #[0, 3, 0] compacted).map (·.1) == some 3 := by
  native_decide

/-- The same assertion between two inputs three times, scaled. -/
def scaledProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  eq0 (← x - y)
  eq0 (← y - x)
  eq0 (← (← (← lit 2) * x) - (← (← lit 2) * y))

-- An equality of two inputs keeps its row, once.
example : outputOf scaledProgram #[3, 3, 0] compacted ==
    some (1, 4, [0, 1, 2, 3], [1, 3, 3, 0]) := by
  native_decide

/-! ### Soundness -/

-- The old pass took `num2bits 2 x` for `eq0 x` and dropped the eq0.
def rangeThenZero : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 2 x
  eq0 x

-- The old pass named the bits and the next variable alike and dropped `eq0 s`.
def bitThenShare : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let bits ← num2bits 1 x
  let s ← share y
  eq0 bits[0]
  eq0 s

/-- Every list of `n` values. -/
def assignments : ℕ → List (List (ZMod 7))
  | 0 => [[]]
  | n + 1 => (assignments n).flatMap fun rest ↦ (List.range 7).map fun v ↦ (v : ZMod 7) :: rest

/-- ONE, then `values`. -/
def wires (values : List (ZMod 7)) (i : ℕ) : ZMod 7 :=
  if i = 0 then 1 else values.getD (i - 1) 0

def holds (rows : Rows 7) (w : ℕ → ZMod 7) : Bool :=
  (firstFailingQuadratic rows.rows w).isNone

/-- Some values of the wires past the inputs satisfy `rows`. -/
def accepts (rows : Rows 7) (inputs : List (ZMod 7)) : Bool :=
  (assignments (rows.numWires - 1 - rows.numInputs)).any fun rest ↦
    holds rows (wires (inputs ++ rest))

/-- The rows before and after `passes` accept the same inputs. -/
def sameInputs (program : ClapM 7 Unit) (passes : Passes := compacted) : Bool :=
  let (circuit, σ, rows) := loweredOf program
  let (out, _) := runRows passes circuit σ rows
  (assignments 3).all fun inputs ↦ accepts rows inputs == accepts out inputs

/-- Every witness of the rows after the passes, taken back through compaction, the free rows and
the substitution, satisfies the rows before, with the same inputs. -/
def liftsBack (program : ClapM 7 Unit) : Bool :=
  let (circuit, σ, rows) := loweredOf program
  let θ := UnionFind.build circuit σ rows
  let (beforeFree, _) := runRows { unionFind := true, duplicates := true } circuit σ rows
  let (reduced, _) := FreeRows.run beforeFree
  let (out, _) := Compact.run reduced
  (assignments (out.numWires - 1)).all fun values ↦
    let w := Compact.embed reduced (wires values)
    let w := FreeRows.extend beforeFree w
    let w := fun i ↦ evalCoeffs w (θ.apply i)
    !holds out (wires values) || (holds rows w && (List.range 4).all fun i ↦ w i == wires values i)

/-- Two copies of `isZero x` asserted equal. -/
def twoIsZero : ClapM 7 Unit := do
  let x ← input 0
  let o1 ← isZero x
  let o2 ← isZero x
  eq0 (← o1 - o2)

-- Elimination puts the high bit in terms of x and the low bit, and the eq0 stays.
example : formsOf rangeThenZero [4, 5] == [[(4, 1)], [(1, 4), (4, 3)]] &&
    (outputOf rangeThenZero #[0, 0, 0] compacted).map (·.1) == some 3 := by
  native_decide
-- The bit and the share become the inputs they equal, and the rows on the inputs stay.
example : formsOf bitThenShare [4, 5] == [[(1, 1)], [(2, 1)]] &&
    (outputOf bitThenShare #[0, 0, 0] compacted).map (·.1) == some 3 := by
  native_decide

example : [rangeThenZero, bitThenShare, twoIsZero].all (sameInputs ·) := by native_decide
-- Every witness of the rows after the passes, put back on the input wires and through the
-- substitution, satisfies the rows before, with the same inputs.
example : [rangeThenZero, bitThenShare, twoIsZero].all liftsBack &&
    (loweredOf twoIsZero).2.2.numWires == 8 && (countsOf twoIsZero).2 == 6 := by
  native_decide

/-! ### Messages -/

-- A failure is shown at the first row before the passes that the witness fails.
example : [witnessError repeatsProgram #[0, 3, 2] #[],
    witnessError constantsProgram #[3, 0, 0] #[],
    witnessError rowEqualityProgram #[2, 1, 6] #[], witnessError rangeThenZero #[1, 0, 0] #[],
    witnessError bitThenShare #[0, 1, 0] #[], witnessError fpmulProgram (fpmulInputs 4) #[5]].map why ==
    [witnessError repeatsProgram #[0, 3, 2] #[] compacted,
    witnessError constantsProgram #[3, 0, 0] #[] compacted,
    witnessError rowEqualityProgram #[2, 1, 6] #[] compacted,
    witnessError rangeThenZero #[1, 0, 0] #[] compacted,
    witnessError bitThenShare #[0, 1, 0] #[] compacted,
    witnessError fpmulProgram (fpmulInputs 4) #[5] compacted].map why := by
  native_decide

-- The false row comes after repeated rows, and its assertion and gate are the input's.
def rowAfterRepeatLine : Nat := currentLine%
clap def rowAfterRepeatProgram : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let z ← liftM (mkVar (p := 7) 2)
  let _ ← num2bits 2 x
  eq0 (← x - y)
  eq0 (← x - y)
  eq0 (← z - x)

-- The passes that renumber the rows also give the row's place after them.
example : let line := rowAfterRepeatLine + 8
    let message (place : String) := lines ([
      s!"the witness does not satisfy {place}: A·w = 1, B·w = 1, (A·w)(B·w) = 1, but C·w = 0 (mod 7)",
      "• assertion 5 (gate 3: eq0) is false for these inputs: e6 := v2 - v0"] ++
      framed line 2 "rowAfterRepeatProgram" "eq0 (← z - x)" (path := file) [])
    [{}, onlyCfold, compacted, Opt.all].map
      (witnessError rowAfterRepeatProgram #[1, 1, 2] #[] ·) ==
    [message "row 5", message "row 5", message "row 5 before the passes, row 3 after them",
      message "row 5 before the passes, row 3 after them"] := by
  native_decide

/-- Bits asserted to be 1, which the generated bits of 0 are not. -/
def bitsAllOne : ClapM 7 Unit := do
  let x ← input 0
  let b ← num2bits 2 x
  eq0 (← b[0] - (← lit 1))
  eq0 (← b[1] - (← lit 1))

-- The passes replace the bits by 1 and drop the row the witness fails, which is still shown.
example : let message := witnessError bitsAllOne #[0, 0, 0] #[] compacted
    message.startsWith "the witness does not satisfy row 3 before the passes, which drop it:" &&
      why message == why (witnessError bitsAllOne #[0, 0, 0] #[]) := by
  native_decide

-- Share sites are found before the passes.
clap def repeatThenSiteProgram : ClapM 7 Unit := do
  let x ← liftM (mkVar (p := 7) 0)
  let y ← liftM (mkVar (p := 7) 1)
  let z ← liftM (mkVar (p := 7) 2)
  let s ← x + y
  eq0 s
  eq0 s
  let xy ← x * y
  eq0 (← xy * z)

example : [repeatThenSiteProgram, cubicProgram, dotProgram, foldedSiteProgram].all fun program ↦
    compiledMessage program Opt.all == compiledMessage program onlyCfold := by
  native_decide

/-! ### Programs without repeats -/

-- Without repeats, equalities or rows to eliminate, the R1CS and witness are kept.
example : [compiledWith sharedProgram compacted == compiledWith sharedProgram {},
    compiledWith dotSharedProgram compacted #[1, 3, 2] ==
      compiledWith dotSharedProgram {} #[1, 3, 2],
    compiledWith linearProgram compacted #[1, 2, 3] == compiledWith linearProgram {} #[1, 2, 3],
    compiledWith productProgram compacted #[2, 3, 6] ==
      compiledWith productProgram {} #[2, 3, 6]].all id := by
  native_decide
-- A range check alone loses its recomposition row to elimination.
example : [outputOf bitsProgram #[3, 0, 0] {}, outputOf bitsProgram #[3, 0, 0] compacted] ==
    [some (3, 6, [0, 1, 2, 3, 4, 5], [1, 3, 0, 0, 1, 1]),
      some (2, 5, [0, 1, 2, 3, 4], [1, 3, 0, 0, 1])] := by
  native_decide

-- Assertions on gate outputs replace them, and every row still holds.
example : [(compiledWith chainProgram compacted #[2, 3, 2]).1,
    (compiledWith isZeroProgram compacted #[2, 2, 0]).1,
    (compiledWith isZeroSharedProgram compacted #[0, 3, 0]).1] == ["ok", "ok", "ok"] := by
  native_decide
example : [(checkedWith fpmulProgram (fpmulInputs 3) #[5] {}).toOption,
    (checkedWith fpmulProgram (fpmulInputs 3) #[5] compacted).toOption].map
    (·.map fun (r, w) ↦ (r.constraints.size, w.elements.size)) ==
      [some (97, 93), some (76, 72)] := by
  native_decide

/-! ### Each pass on its own -/

/-- Rows over ONE and two inputs with unsorted, repeated and zero terms. -/
def messyRows : Rows 7 := ⟨3, 2, #[
  ⟨[(2, 1), (1, 1), (2, 0)], [(0, 1)], []⟩,
  ⟨[(1, 2), (2, 2)], [(0, 1)], []⟩,
  ⟨[(1, 1), (1, 3)], [(0, 1)], [(2, 1), (0, 1)]⟩]⟩

-- The rows passes put each row in order and drop the scaled copy.
example : let (out, origin) := runRows rowsPasses #[] (sourceOf #[]).σ messyRows
    !Duplicates.isNormal messyRows && Duplicates.isNormal out && out.rows.size == 2 &&
      (List.range 2).map origin.row == [0, 2] &&
      out.rows.toList.map (fun q ↦ (key q.A, key q.C)) ==
        [([(1, 1), (2, 1)], []), ([(1, 4)], [(0, 1), (2, 1)])] := by
  native_decide

-- Compaction keeps ONE and the inputs, and leaves no wire past them out of every row.
example : [repeatsProgram, constantsProgram, rowEqualityProgram, twoIsZero].all fun program ↦
    let reduced := rowsWith program rowsPasses
    let (circuit, σ, rows) := loweredOf program
    let (out, origin) := runRows compacted circuit σ rows
    Compact.isNormal out && (List.range 4).all (fun i ↦ origin.wire i == i) &&
      (reduced.numWires == out.numWires || !Compact.isNormal reduced) := by
  native_decide

/-! ## Methods of unionFind, duplicates and freeRows -/

/-- A share of a sum of three inputs and a test of it. -/
def elimProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s ← share (← (← x + y) + z)
  let _ ← isZero s

/-- The same test of a share and of its sum. -/
def elimRepeatProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let e ← x + (← y + y)
  let s ← share e
  let o1 ← isZero s
  let o2 ← isZero e
  eq0 (← o1 - o2)

/-- Range checks of `x * y` and `y * x`, two different heap nodes. -/
def polyKeysProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let b1 ← num2bits 1 (← x * y)
  let b2 ← num2bits 1 (← y * x)
  eq0 (← b1[0] - b2[0])

/-- `(x + 1) * y = z` and `x * y = z - y`. -/
def polyRowsProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  eq0 (← (← (← x + (← lit 1)) * y) - z)
  eq0 (← (← x * y) - (← z - y))

/-- Two unused shares, the second on the first. -/
def freeProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s ← share (← x * y)
  let _ ← share (← s + z)
  eq0 (← x - y)

/-- An unused isZero and unused bits. -/
def keptProgram : ClapM 7 Unit := do
  let x ← input 0
  let _ ← isZero x
  let _ ← num2bits 2 x

/-- Range checks of `x` at widths 1 and 2. -/
def overlapProgram : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 1 x
  let _ ← num2bits 2 x

/-- Range checks of `x` at widths 2 and 1. -/
def overlapReversed : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 2 x
  let _ ← num2bits 1 x

/-- Range checks of `x` at widths 3 and 4, both past `7`. -/
def overlapWide : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 3 x
  let _ ← num2bits 4 x

/-- Two range checks of `x` at width 1 and one at width 2. -/
def overlapRepeat : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 1 x
  let _ ← num2bits 1 x
  let _ ← num2bits 2 x

/-- Bits asserted equal to inputs. -/
def bitsInputsProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let bits ← num2bits 2 x
  eq0 (← bits[0] - y)
  eq0 (← bits[1] - z)

/-- Two rows equal as polynomials once the share is eliminated. -/
def polyElimProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s ← share (← (← x + y) + z)
  eq0 (← (← (← s + (← lit 1)) * y) - z)
  eq0 (← (← (← (← x + y) + z) * y) - (← z - y))

/-! ### Linear elimination -/

-- The share becomes x + y + z, its row goes and the isZero rows read the sum.
example : formsOf elimProgram [4] == [[(1, 1), (2, 1), (3, 1)]] && rowsAfter elimProgram == 2 := by
  native_decide
-- The bits asserted equal to inputs become those inputs and keep their short rows.
example : formsOf bitsInputsProgram [4, 5] == [[(2, 1)], [(3, 1)]] &&
    outputOf bitsInputsProgram #[1, 1, 0] compacted == some (3, 4, [0, 1, 2, 3], [1, 1, 1, 0]) := by
  native_decide
-- The two tests merge only once the share is the sum.
example : gateForms elimRepeatProgram [7, 8] == [[(7, 1)], [(8, 1)]] &&
    formsOf elimRepeatProgram [4, 7, 8] == [[(1, 1), (2, 2)], [(5, 1)], [(6, 1)]] &&
    rowsAfter elimRepeatProgram == 2 := by
  native_decide

/-! ### Polynomial forms -/

-- `x * y` and `y * x` are one key as polynomials, so the gates alone merge the bits.
example : gateForms polyKeysProgram [5] == [[(4, 1)]] := by native_decide
-- The two rows are one polynomial, also once the share is eliminated.
example : Duplicates.keep (loweredOf polyRowsProgram).2.2 == #[0] &&
    [rowsAfter polyRowsProgram, rowsAfter polyElimProgram] == [1, 1] := by
  native_decide

/-! ### Free rows -/

-- The unused shares go one after the other, and their wires with compaction.
example : (FreeRows.drops (loweredOf freeProgram).2.2).2 == #[(1, 5), (0, 4)] &&
    countsOf freeProgram == (1, 4) := by
  native_decide
-- An unused isZero and unused bits stay, their wires are in factors or in two rows. Elimination
-- still takes the recomposition row.
example : (FreeRows.drops (loweredOf keptProgram).2.2).2.isEmpty && rowsAfter keptProgram == 4 := by
  native_decide

/-! ### Range-check overlap -/

-- The wider range check shares the low bits of the narrow one in either order, and its high bits
-- are 0. A second narrow check repeats the first.
example : gateForms overlapProgram [5, 6] == [[(4, 1)], []] &&
    gateForms overlapReversed [5, 6] == [[], [(4, 1)]] &&
    gateForms overlapRepeat [5, 6, 7] == [[(4, 1)], [(4, 1)], []] := by
  native_decide
-- Past `7` the checks also overlap, and their two false rows are one.
example : [rowsAfter overlapProgram, rowsAfter overlapReversed, rowsAfter overlapRepeat,
    rowsAfter overlapWide] == [1, 1, 1, 4] := by
  native_decide

/-! ### Range checks past the field -/

/-- Two range checks of `x` at width 3 with different low bits, which the bits of 0 and of 7 would
satisfy at x = 0. -/
def twoWideBits : ClapM 7 Unit := do
  let x ← input 0
  let b ← num2bits 3 x
  let c ← num2bits 3 x
  eq0 (← (← b[0] - c[0]) - (← lit 1))

/-- The bits of 0 at width 3 with the low bit 1, which the bits of 7 would satisfy. -/
def wideConstantBits : ClapM 7 Unit := do
  let b ← num2bits 3 (← lit 0)
  eq0 (← b[0] - (← lit 1))

/-- Range checks of `x` at widths 3 and 4 with different low bits, which the bits of 7 and of 14
would satisfy at x = 0. -/
def wideOverlapBits : ClapM 7 Unit := do
  let x ← input 0
  let b ← num2bits 3 x
  let c ← num2bits 4 x
  eq0 (← (← b[0] - c[0]) - (← lit 1))

-- Past `7` each gate's last row is the false row `1`, so no witness holds before or after the
-- passes.
example : [twoWideBits, wideConstantBits, wideOverlapBits, overlapWide].all fun program ↦
    let (_, _, rows) := loweredOf program
    !accepts rows [0, 0, 0] && !accepts (rowsWith program) [0, 0, 0] := by
  native_decide

/-! ### A zero operand and factors -/

/-- An isZero of `0 * x`, whose inverse is in no row, and a share of `y`. -/
def zeroIsZero : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let _ ← isZero (← (← lit 0) * x)
  let _ ← share y

/-- `b = x + y` and `a = 3b`, with `a` in a factor. -/
def factorProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let b ← share (← x + y)
  let a ← share (← (← lit 3) * b)
  eq0 (← (← a * z) - x)

-- The isZero of `0 * x` is on the constant 0 and the share of y is y, so no row is left.
example : [outputOf zeroIsZero #[1, 2, 0] compacted, outputOf zeroIsZero #[1, 2, 0] Opt.all] ==
    [some (0, 4, [0, 1, 2, 3], [1, 1, 2, 0]), some (0, 4, [0, 1, 2, 3], [1, 1, 2, 0])] := by
  native_decide

-- Once `a` is `3b`, `b` is in a factor of the last row, and elimination still replaces it.
example : formsOf factorProgram [4, 5] == [[(1, 1), (2, 1)], [(1, 3), (2, 3)]] &&
    countsOf factorProgram == (1, 4) := by
  native_decide

/-! ### The methods keep the inputs accepted -/

example : [elimProgram, polyKeysProgram, polyRowsProgram, freeProgram, keptProgram, overlapProgram,
    overlapReversed, bitsInputsProgram, polyElimProgram, zeroIsZero, factorProgram].all
      (sameInputs ·) := by native_decide
example : [elimProgram, polyKeysProgram, polyRowsProgram, freeProgram, keptProgram, overlapProgram,
    overlapReversed, bitsInputsProgram, polyElimProgram].all liftsBack := by native_decide

-- Output rows hold on the generated witness, and a failure is shown as without passes.
example : [outputOf elimProgram #[1, 2, 3] compacted, outputOf freeProgram #[2, 2, 5] compacted,
    outputOf overlapProgram #[1, 0, 0] compacted].all Option.isSome := by
  native_decide
example : [(polyRowsProgram, (#[1, 2, 3] : Array (ZMod 7))), (freeProgram, #[1, 2, 0]),
    (overlapProgram, #[2, 0, 0]), (bitsInputsProgram, #[1, 0, 0]),
    (polyElimProgram, #[1, 1, 1])].all fun (program, inputs) ↦
      why (witnessError program inputs #[] compacted) ==
        why (witnessError program inputs #[] {}) := by
  native_decide

/-! ## Inline pass -/

/-- Only `inline`. -/
def onlyInline : Passes := { inline := true }

/-- The rows passes with `inline` and compaction. -/
def inlined : Passes := { compacted with inline := true }

/-- Witness lift check including `Inline.back`. -/
def inlineLiftsBack (program : ClapM 7 Unit) : Bool :=
  let (circuit, σ, rows) := loweredOf program
  let θ := UnionFind.build circuit σ rows
  let (afterUf, _) := UnionFind.run circuit σ rows
  let (afterInl, _) := Inline.runRows afterUf
  let (beforeFree, _) := Duplicates.run afterInl
  let (reduced, _) := FreeRows.run beforeFree
  let (out, _) := Compact.run reduced
  (assignments (out.numWires - 1)).all fun values ↦
    let w := Compact.embed reduced (wires values)
    let w := FreeRows.extend beforeFree w
    let w := Inline.back afterUf w
    let w := fun i ↦ evalCoeffs w (θ.apply i)
    !holds out (wires values) || (holds rows w && (List.range 4).all fun i ↦ w i == wires values i)

/-! ### Pre-lowering boolean reduction -/

/-- Boolean multiplication `b * (b * x)` where `b` is asserted boolean. -/
def boolMulAssertProgram : ClapM 7 Unit := do
  let b ← input 0
  let x ← input 1
  let z ← input 2
  Lang.FB.assertBool b
  let bx ← b * x
  let bbx ← b * bx
  eq0 (← bbx - z)

/-- Boolean multiplication `b * (b * y)` where `b` comes from `num2bits`. -/
def boolMulBitsProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let bits ← num2bits 2 x
  let b := bits[0]
  let by_ ← b * y
  let bby ← b * by_
  eq0 (← bby - z)

/-- Boolean multiplication `b * (b * y)` where `b` comes from `isZero`. -/
def boolMulIsZeroProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let b ← isZero x
  let by_ ← b * y
  let bby ← b * by_
  eq0 (← bby - z)

/-- Chained multiplexer on the same boolean selector without shares. -/
def chainedMuxProgram : ClapM 7 Unit := do
  let s ← input 0
  let x ← input 1
  let y ← input 2
  Lang.FB.assertBool s
  let m1 ← Lang.conditionalSwap s x y
  let m2 ← Lang.conditionalSwap s m1 (← lit 3)
  eq0 (← m2 - y)

/-- Boolean algebra chain `(a xor b) * (1 - b) = a * (1 - b)` without shares. -/
def boolChainProgram : ClapM 7 Unit := do
  let a ← input 0
  let b ← input 1
  Lang.FB.assertBool a
  Lang.FB.assertBool b
  let xab ← Lang.FB.xor a b
  let nb ← Lang.not b
  let prod ← xab * nb
  let anb ← Lang.FB.and a nb
  eq0 (← prod - anb)

/-- Redundant `assertBool (a * b)` on already boolean inputs without shares. -/
def boolAndRedundantProgram : ClapM 7 Unit := do
  let a ← input 0
  let b ← input 1
  Lang.FB.assertBool a
  Lang.FB.assertBool b
  let ab ← Lang.FB.and a b
  Lang.FB.assertBool ab

-- Non-rank-1 boolean programs compile with `inline` and fail without it.
example : [boolMulAssertProgram, boolMulBitsProgram, boolMulIsZeroProgram, chainedMuxProgram,
    boolChainProgram, boolAndRedundantProgram].all fun program ↦
    compiledMessage program {} != "ok" &&
    compiledMessage program onlyCfold != "ok" &&
    compiledMessage program onlyInline == "ok" &&
    compiledMessage program Opt.all == "ok" := by
  native_decide

-- Valid witnesses pass and invalid witnesses fail for pre-lowering boolean rewrites.
example : [outputOf boolMulAssertProgram #[1, 5, 5] Opt.all,
    outputOf boolMulAssertProgram #[0, 5, 0] Opt.all,
    outputOf boolMulBitsProgram #[3, 5, 5] Opt.all,
    outputOf boolMulBitsProgram #[2, 5, 0] Opt.all,
    outputOf boolMulIsZeroProgram #[0, 5, 5] Opt.all,
    outputOf boolMulIsZeroProgram #[4, 5, 0] Opt.all,
    outputOf chainedMuxProgram #[1, 4, 4] Opt.all,
    outputOf chainedMuxProgram #[0, 5, 3] Opt.all].all Option.isSome &&
    [witnessError boolMulAssertProgram #[1, 5, 4] #[] Opt.all,
    witnessError boolMulAssertProgram #[2, 5, 0] #[] Opt.all,
    witnessError boolMulBitsProgram #[3, 5, 4] #[] Opt.all,
    witnessError boolMulIsZeroProgram #[0, 5, 4] #[] Opt.all,
    witnessError chainedMuxProgram #[1, 4, 3] #[] Opt.all,
    witnessError chainedMuxProgram #[0, 5, 4] #[] Opt.all].all (· != "ok") := by
  native_decide

-- Redundant boolean equations fold away under `Opt.all` leaving only the two bit anchors.
example : [(outputOf boolChainProgram #[1, 0, 0] Opt.all).map (·.1),
    (outputOf boolAndRedundantProgram #[1, 1, 0] Opt.all).map (·.1)] == [some 2, some 2] := by
  native_decide

/-! ### Post-lowering quadratic and boolean inlining -/

/-- Shared product combined with a common factor in the next assertion. -/
def commonFactorShareProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s ← share (← x * y)
  eq0 (← (← (← x * z) - s) - (← lit 2))

/-- Linear triples nonzero at `(1, 3, 0)` over `ZMod 7`. -/
def wideLinearTriples : List (ℕ × ℕ × ℕ) :=
  let all := (List.range 6).flatMap fun a0 ↦
    let a := a0 + 1
    (List.range 7).flatMap fun b ↦
      if (a + 3 * b) % 7 == 0 then []
      else (List.range 7).map fun c ↦ (a, b, c)
  all.take 136

/-- Quadratic share read in two linear sums past the Markowitz fill-in bound. -/
def wideLinearQuadShareProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let mut terms1 : List (HashConsM.BoundRef 7) := []
  let mut terms2 : List (HashConsM.BoundRef 7) := []
  let mut idx := 0
  for (a, b, c) in wideLinearTriples do
    let ax ← (← lit (a : ZMod 7)) * x
    let by_ ← (← lit (b : ZMod 7)) * y
    let cz ← (← lit (c : ZMod 7)) * z
    let flag ← isZero (← (← ax + by_) + cz)
    if idx < 68 then terms1 := flag :: terms1 else terms2 := flag :: terms2
    idx := idx + 1
  let s ← share (← x * y)
  let c3 ← lit 3
  let acc1 ← terms1.foldlM (· + ·) c3
  let acc2 ← terms2.foldlM (· + ·) c3
  eq0 (← acc1 - s)
  eq0 (← acc2 - s)

/-- Shared boolean `and`, `or`, `xor` and `conditionallyAssert` chain. -/
def sharedBoolChainProgram : ClapM 7 Unit := do
  let a ← input 0
  let b ← input 1
  Lang.FB.assertBool a
  Lang.FB.assertBool b
  let ab ← share (← Lang.FB.and a b)
  let o ← share (← Lang.FB.or ab b)
  let xr ← share (← Lang.FB.xor o a)
  Lang.FB.conditionallyAssert b xr

/-- Shared chained multiplexer on the same boolean selector. -/
def sharedMuxChainProgram : ClapM 7 Unit := do
  let s ← input 0
  let x ← input 1
  let y ← input 2
  Lang.FB.assertBool s
  let m1 ← share (← Lang.conditionalSwap s x y)
  let m2 ← share (← Lang.conditionalSwap s m1 (← lit 3))
  eq0 (← m2 - y)

/-- Single boolean anchor constraint. -/
def onlyAssertBoolProgram : ClapM 7 Unit := do
  let x ← input 0
  Lang.FB.assertBool x

/-- Single two-bit range check. -/
def onlyNum2BitsProgram : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 2 x

-- Common-factor quadratic share collapses from two rows to one row and drops its wire.
example : let c := rowsWith commonFactorShareProgram compacted
    let i := rowsWith commonFactorShareProgram inlined
    (c.rows.size, c.numWires) == (2, 5) && (i.rows.size, i.numWires) == (1, 4) := by
  native_decide

-- Quadratic share inlines into two wide linear rows past the Markowitz fill-in bound.
example : let c := rowsWith wideLinearQuadShareProgram compacted
    let i := rowsWith wideLinearQuadShareProgram inlined
    i.rows.size + 1 == c.rows.size && i.numWires + 1 == c.numWires &&
    (outputOf wideLinearQuadShareProgram #[1, 3, 0] inlined).isSome := by
  native_decide

-- Shared boolean and multiplexer chains shrink both rows and wires under `inlined`.
example : let bc := rowsWith sharedBoolChainProgram compacted
    let bi := rowsWith sharedBoolChainProgram inlined
    let mc := rowsWith sharedMuxChainProgram compacted
    let mi := rowsWith sharedMuxChainProgram inlined
    bi.rows.size < bc.rows.size && bi.numWires < bc.numWires &&
    (mc.rows.size, mc.numWires) == (3, 5) && (mi.rows.size, mi.numWires) == (2, 4) := by
  native_decide

-- Boolean anchor rows are never dropped by self-reduction.
example : [(rowsWith onlyAssertBoolProgram inlined).rows.size,
    (rowsWith onlyNum2BitsProgram inlined).rows.size] == [1, 2] &&
    [(outputOf onlyAssertBoolProgram #[1, 0, 0] Opt.all).map (·.1),
    (outputOf onlyNum2BitsProgram #[2, 0, 0] Opt.all).map (·.1)] == [some 1, some 2] := by
  native_decide

-- Post-lowering inlining preserves accepted inputs and lifts every witness back.
example : [commonFactorShareProgram, sharedBoolChainProgram, sharedMuxChainProgram,
    onlyAssertBoolProgram, onlyNum2BitsProgram].all fun program ↦
    sameInputs program inlined && inlineLiftsBack program := by
  native_decide

/-! ### Mutual exclusion and one-hot reduction -/

/-- Largest wire index appearing in row `q`. -/
private def maxWireOfRow (q : NormalQuadratic 7) : ℕ :=
  let mA := q.A.foldl (fun acc (i, _) ↦ max acc i) 0
  let mB := q.B.foldl (fun acc (i, _) ↦ max acc i) mA
  q.C.foldl (fun acc (i, _) ↦ max acc i) mB

/-- Group rows by their maximum wire index. -/
private def bucketRows (rows : Rows 7) : Array (List (NormalQuadratic 7)) :=
  rows.rows.foldl (init := Array.replicate rows.numWires []) fun acc q ↦
    let mw := maxWireOfRow q
    if mw < acc.size then acc.modify mw (q :: ·) else acc

/-- Check whether row `q` holds on wire array `w`. -/
private def holdsArr (w : Array (ZMod 7)) (q : NormalQuadratic 7) : Bool :=
  let wf (i : ℕ) : ZMod 7 := w[i]?.getD 0
  evalCoeffs wf q.A * evalCoeffs wf q.B == evalCoeffs wf q.C

/-- Exact backtracking search for a satisfying assignment of `rows` extending `inputs`. -/
private def acceptsFastWith (numWires numInputs : ℕ)
    (buckets : Array (List (NormalQuadratic 7))) (inputs : List (ZMod 7)) : Bool :=
  let initW : Array (ZMod 7) := Array.ofFn fun i : Fin numWires ↦
    if i.val == 0 then 1
    else if i.val ≤ numInputs then inputs.getD (i.val - 1) 0
    else 0
  let okPrefix := (List.range (min numWires (numInputs + 1))).all fun k ↦
    (buckets[k]?.getD []).all (holdsArr initW)
  if !okPrefix then false
  else go buckets initW (numInputs + 1) numWires
where
  go (buckets : Array (List (NormalQuadratic 7))) (w : Array (ZMod 7)) (k : ℕ) : ℕ → Bool
    | 0 => true
    | fuel + 1 =>
      if k ≥ w.size then true
      else
        let qs := buckets[k]?.getD []
        (List.range 7).any fun v ↦
          let w' := w.setIfInBounds k (v : ZMod 7)
          qs.all (holdsArr w') && go buckets w' (k + 1) fuel

/-- Enumerate all satisfying wire assignments of `rows` by max-wire backtracking. -/
private def allSatWitnesses (rows : Rows 7) : List (Array (ZMod 7)) :=
  let buckets := bucketRows rows
  let initW := (Array.replicate rows.numWires (0 : ZMod 7)).setIfInBounds 0 1
  if !(buckets[0]?.getD []).all (holdsArr initW) then []
  else go buckets initW 1 rows.numWires
where
  go (buckets : Array (List (NormalQuadratic 7))) (w : Array (ZMod 7)) (k : ℕ) :
      ℕ → List (Array (ZMod 7))
    | 0 => [w]
    | fuel + 1 =>
      if k ≥ w.size then [w]
      else
        let qs := buckets[k]?.getD []
        (List.range 7).flatMap fun v ↦
          let w' := w.setIfInBounds k (v : ZMod 7)
          if qs.all (holdsArr w') then go buckets w' (k + 1) fuel else []

/-- Maximum trace slot referenced by each heap node plus one, or zero when constant. -/
private def heapMaxSlots (σ : HashConsSt 7) : Array ℕ :=
  Id.run do
    let mut out : Array ℕ := Array.emptyWithCapacity σ.size
    for i in [0:σ.size] do
      let ms := match σ.exprs[i]? with
        | some (.c _) => 0
        | some (.v s) => s + 1
        | some (.binary_op l r _) => max (out[l]?.getD 0) (out[r]?.getD 0)
        | none => 0
      out := out.push ms
    return out

/-- Evaluate heap nodes up to `hi` in bottom-up order against trace array `T`. -/
private def evalRefsArr (σ : HashConsSt 7) (T : Array (ZMod 7)) (refs : List ExprRef) : Bool :=
  let hi := refs.foldl max 0
  Id.run do
    let mut cache : Array (Option (ZMod 7)) := Array.emptyWithCapacity (hi + 1)
    for i in [0:hi + 1] do
      let v := match σ.exprs[i]? with
        | some (.c k) => some k
        | some (.v s) => T[s]?
        | some (.binary_op l r' op) =>
          match cache[l]?.join, cache[r']?.join with
          | some a, some b =>
            match op with
            | .add => some (a + b)
            | .sub => some (a - b)
            | .mul => some (a * b)
          | _, _ => none
        | none => none
      cache := cache.push v
    return refs.all fun r ↦ cache[r]?.join == some 0

/-- Exact backtracking search for a satisfying trace of `cs` extending `inputs`. -/
private def acceptsCsWith (numInputs numSlots : ℕ) (σ : HashConsSt 7)
    (buckets : Array (List ExprRef)) (inputs : List (ZMod 7)) : Bool :=
  let initT : Array (ZMod 7) := Array.ofFn fun i : Fin numSlots ↦
    if i.val < numInputs then inputs.getD i.val 0 else 0
  let okPrefix := (List.range (min (numSlots + 1) (numInputs + 1))).all fun k ↦
    let refs := buckets[k]?.getD []
    refs.isEmpty || evalRefsArr σ initT refs
  if !okPrefix then false
  else go σ buckets initT numInputs numSlots
where
  go (σ : HashConsSt 7) (buckets : Array (List ExprRef)) (T : Array (ZMod 7)) (slot : ℕ) :
      ℕ → Bool
    | 0 => true
    | fuel + 1 =>
      if slot ≥ T.size then true
      else
        let refs := buckets[slot + 1]?.getD []
        (List.range 7).any fun v ↦
          let T' := T.setIfInBounds slot (v : ZMod 7)
          (refs.isEmpty || evalRefsArr σ T' refs) && go σ buckets T' (slot + 1) fuel

/-- Exact acceptance equivalence for rows passes using pruned backtracking. -/
def sameInputsFast (program : ClapM 7 Unit) (passes : Passes := compacted) : Bool :=
  let (circuit, σ, rows) := loweredOf program
  let (out, _) := runRows passes circuit σ rows
  let bRows := bucketRows rows
  let bOut := bucketRows out
  (assignments 3).all fun inputs ↦
    acceptsFastWith rows.numWires rows.numInputs bRows inputs ==
      acceptsFastWith out.numWires out.numInputs bOut inputs

/-- Exact acceptance equivalence across pre-lowering `runCs`, lowering and `runRows`. -/
def csSameInputs (program : ClapM 7 Unit) (passes : Passes) : Bool :=
  let circuit := circuitOf program
  let cs := constraintsOf program
  let numVars := circuit.numVars 3
  let (cs', _) := Opt.runCs passes cs
  match lowerRows cs' 3 0 numVars with
  | .error _ => false
  | .ok base =>
    let (out, _) := runRows passes circuit cs'.σ ⟨numVars + 1, 3, base⟩
    let maxS := heapMaxSlots cs.σ
    let bCs := cs.eq0s.foldl (init := Array.replicate (numVars + 1) ([] : List ExprRef))
      fun acc ref ↦
        let ms := maxS[ref]?.getD (numVars + 1)
        if ms < acc.size then acc.modify ms (ref :: ·) else acc
    let bOut := bucketRows out
    (assignments 3).all fun inputs ↦
      acceptsCsWith 3 numVars cs.σ bCs inputs ==
        acceptsFastWith out.numWires out.numInputs bOut inputs

/-- Exact witness lift check over every satisfying output witness via `Inline.back`. -/
def inlineLiftsBackFast (program : ClapM 7 Unit) : Bool :=
  let (circuit, σ, rows) := loweredOf program
  let θ := UnionFind.build circuit σ rows
  let (afterUf, _) := UnionFind.run circuit σ rows
  let ((afterInl, _), inlLog) := Inline.runWithLog afterUf
  let (beforeFree, _) := Duplicates.run afterInl
  let (reduced, _) := FreeRows.run beforeFree
  let (out, _) := Compact.run reduced
  (allSatWitnesses out).all fun arr ↦
    let outW (i : ℕ) : ZMod 7 := arr[i]?.getD 0
    let w := Compact.embed reduced outW
    let w := FreeRows.extend beforeFree w
    let w := Inline.applyBack inlLog w
    let w := fun i ↦ evalCoeffs w (θ.apply i)
    holds rows w && (List.range 4).all fun i ↦ w i == outW i

/-- Unshared `oneHotRaw 4` followed by `xorScan true'` with output multiplied by an input. -/
def unsharedOneHotXorMulProgram : ClapM 7 Unit := do
  let idx ← input 0
  let x ← input 1
  let z ← input 2
  let hot ← Lang.oneHotRaw 4 idx
  let true' ← Lang.FB.ofBool true
  let mask ← Lang.FArray.xorScan true' hot
  let masked ← mask[3] * x
  eq0 (← masked - z)

/-- Unshared `oneHotRaw 4` followed by `xorScan true'` with outputs asserted equal to inputs. -/
def unsharedOneHotXorPinProgram : ClapM 7 Unit := do
  let idx ← input 0
  let x ← input 1
  let z ← input 2
  let hot ← Lang.oneHotRaw 4 idx
  let true' ← Lang.FB.ofBool true
  let mask ← Lang.FArray.xorScan true' hot
  eq0 (← mask[1] - x)
  eq0 (← mask[3] - z)

/-- Shared `oneHotRaw 4` followed by a three-step shared `xorScan` chain. -/
def sharedOneHotXorScanProgram : ClapM 7 Unit := do
  let idx ← input 0
  let x ← input 1
  let z ← input 2
  let hot ← Lang.oneHotRaw 4 idx
  let m0 ← Lang.not hot[0]
  let s1 ← share (← Lang.FB.xor m0 hot[1])
  let s2 ← share (← Lang.FB.xor s1 hot[2])
  let s3 ← share (← Lang.FB.xor s2 hot[3])
  eq0 (← (← s3 * x) - z)

/-- Product `(eq x 1) * (eq x 2)` asserted equal to `y`. -/
def disjointEqProdProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let e1 ← Lang.eq x (← lit 1)
  let e2 ← Lang.eq x (← lit 2)
  let prod ← e1 * e2
  eq0 (← prod - y)

/-- Redundant zero assertion `(eq x 1) * (eq x 2) = 0`. -/
def disjointEqZeroProgram : ClapM 7 Unit := do
  let x ← input 0
  let e1 ← Lang.eq x (← lit 1)
  let e2 ← Lang.eq x (← lit 2)
  eq0 (← e1 * e2)

/-- Redundant `assertBool` on the sum of a three-element `oneHotRaw`. -/
def oneHotBoolSumProgram : ClapM 7 Unit := do
  let x ← input 0
  let hot ← Lang.oneHotRaw 3 x
  let s ← (← hot[0] + hot[1]) + hot[2]
  Lang.FB.assertBool s

/-- Redundant `assertBool` on a shared sum of a three-element `oneHotRaw`. -/
def sharedOneHotBoolSumProgram : ClapM 7 Unit := do
  let x ← input 0
  let hot ← Lang.oneHotRaw 3 x
  let s ← share (← (← hot[0] + hot[1]) + hot[2])
  Lang.FB.assertBool s

/-- Wraparound regression test with `oneHotRaw 9` over `ZMod 7` multiplying `hot[0]` and `hot[7]`. -/
def oneHotWrapProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let hot ← Lang.oneHotRaw 9 x
  let prod ← hot[0] * hot[7]
  eq0 (← prod - y)

-- Unshared one-hot `xorScan` fails without `inline` and compiles and preserves inputs with it.
example : [unsharedOneHotXorMulProgram, unsharedOneHotXorPinProgram].all fun program ↦
    compiledMessage program {} != "ok" &&
    compiledMessage program onlyCfold != "ok" &&
    compiledMessage program onlyInline == "ok" &&
    compiledMessage program Opt.all == "ok" &&
    csSameInputs program onlyInline &&
    csSameInputs program Opt.all := by
  native_decide

-- Post-lowering scan collapse drops all three quadratic XOR-share rows and wires.
example : countsOf sharedOneHotXorScanProgram compacted == (12, 15) &&
    countsOf sharedOneHotXorScanProgram inlined == (9, 12) &&
    (outputOf sharedOneHotXorScanProgram #[2, 5, 0] Opt.all).map (fun (r, w, _, _) ↦ (r, w)) ==
      some (9, 12) &&
    (outputOf sharedOneHotXorScanProgram #[4, 5, 5] Opt.all).map (fun (r, w, _, _) ↦ (r, w)) ==
      some (9, 12) &&
    sameInputsFast sharedOneHotXorScanProgram inlined &&
    csSameInputs sharedOneHotXorScanProgram Opt.all &&
    inlineLiftsBackFast sharedOneHotXorScanProgram := by
  native_decide

-- Disjoint `eq` products collapse to zero and dead tautological `isZero` pairs drop.
example : countsOf disjointEqZeroProgram compacted == (5, 8) &&
    countsOf disjointEqZeroProgram inlined == (0, 4) &&
    (outputOf disjointEqZeroProgram #[1, 0, 0] Opt.all).map (·.1) == some 0 &&
    (outputOf disjointEqProdProgram #[1, 0, 0] Opt.all).isSome &&
    (outputOf disjointEqProdProgram #[2, 0, 0] Opt.all).isSome &&
    witnessError disjointEqProdProgram #[1, 1, 0] #[] Opt.all != "ok" &&
    countsOf oneHotBoolSumProgram compacted == (7, 10) &&
    countsOf oneHotBoolSumProgram inlined == (0, 4) &&
    (outputOf oneHotBoolSumProgram #[1, 0, 0] Opt.all).map (·.1) == some 0 &&
    countsOf sharedOneHotBoolSumProgram inlined == (0, 4) &&
    (outputOf sharedOneHotBoolSumProgram #[1, 0, 0] Opt.all).map (·.1) == some 0 &&
    [disjointEqProdProgram, disjointEqZeroProgram, oneHotBoolSumProgram,
      sharedOneHotBoolSumProgram].all fun program ↦
      sameInputsFast program inlined && inlineLiftsBackFast program := by
  native_decide

-- Over `ZMod 7`, `hot[0]` and `hot[7]` share residue zero and must not be marked exclusive.
example : (outputOf oneHotWrapProgram #[0, 1, 0] Opt.all).isSome &&
    witnessError oneHotWrapProgram #[0, 0, 0] #[] Opt.all != "ok" &&
    sameInputsFast oneHotWrapProgram inlined &&
    csSameInputs oneHotWrapProgram Opt.all &&
    inlineLiftsBackFast oneHotWrapProgram := by
  native_decide

/-! ### Markowitz fill-in bound -/

/-- Sum of the first `n` inputs over `ZMod 7`. -/
def sumInputs7 (n : ℕ) : ClapM 7 (BoundRef 7) := do
  let mut acc ← input 0
  for k in List.range (n - 1) do
    acc ← acc + (← input (k + 1))
  return acc

/-- Single-use 24-term linear share feeding one product row. -/
def wideSingleUseSumProgram : ClapM 7 Unit := do
  let s ← share (← sumInputs7 24)
  eq0 (← (← s * (← input 0)) - (← input 1))

/-- High-fanout 20-term linear share read in eight distinct quadratic rows. -/
def highFanoutGuardProgram : ClapM 7 Unit := do
  let s ← share (← sumInputs7 20)
  for k in List.range 8 do
    eq0 (← (← s * (← input k)) - (← input (k + 8)))

/-- Linear sum equated to a high-fanout quadratic share. -/
def eqOccTransferProgram : ClapM 7 Unit := do
  let v ← share (← sumInputs7 24)
  let u ← share (← (← input 0) * (← input 1))
  eq0 (← u - v)
  for k in List.range 8 do
    eq0 (← (← u * (← input (k + 2))) - (← input (k + 10)))

/-- Standalone 64-bit range check over BN254. -/
def num2bits64Program : ClapM Primes.bn254 Unit := do
  let x ← liftM (mkVar (p := Primes.bn254) 0)
  let _ ← num2bits 64 x

/-- Small multi-gate linear sum used once in a product row. -/
def markowitzElimSmallProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let b ← num2bits 2 x
  let s ← share (← (← (← (← x + y) + z) + b[0]) + b[1])
  eq0 (← (← s * y) - z)

/-- Small linear sum equated to a quadratic share read in another product row. -/
def markowitzTransferSmallProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let v ← share (← (← x + y) + z)
  let u ← share (← x * y)
  eq0 (← u - v)
  eq0 (← (← u * z) - x)

/-- Total nonzero terms across all three matrices of `r`. -/
def totalTerms (r : Clap.Serialize.R1CSv1) : ℕ :=
  r.constraints.foldl (fun n c ↦ n + c.termsA.size + c.termsB.size + c.termsC.size) 0

-- Single-use wide linear sum eliminates its share row and reduces total terms.
example : let r0 := (compile wideSingleUseSumProgram 24 0 {}).toOption
    let r1 := (compile wideSingleUseSumProgram 24 0 compacted).toOption
    r0.map (fun r ↦ (r.constraints.size, r.header.nWires.toNat, totalTerms r)) ==
      some (2, 26, 29) &&
    r1.map (fun r ↦ (r.constraints.size, r.header.nWires.toNat, totalTerms r)) ==
      some (1, 25, 26) := by
  native_decide

-- 64-bit range check drops its recomposition row over BN254.
example : (outputOf num2bits64Program #[42] {}).map (fun (r, w, _, _) ↦ (r, w)) == some (65, 66) &&
    (outputOf num2bits64Program #[42] compacted).map (fun (r, w, _, _) ↦ (r, w)) ==
      some (64, 65) := by
  native_decide

-- High-fanout linear share stays to avoid matrix fill-in across eight rows.
example : (compile highFanoutGuardProgram 20 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (9, 22) &&
    (compile highFanoutGuardProgram 20 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (9, 22) := by
  native_decide

-- Equality sweep transfers occurrences from `u` to `v` so `v` stays uneliminated.
example : (compile eqOccTransferProgram 24 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (11, 27) &&
    (compile eqOccTransferProgram 24 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (10, 26) := by
  native_decide

-- Small Markowitz test programs keep accepted inputs and lift every witness back.
example : [markowitzElimSmallProgram, markowitzTransferSmallProgram].all fun program ↦
    sameInputs program && liftsBack program := by
  native_decide

/-! ### Pairwise quadratic deduction -/

/-- DEMUX products `b * x` and `(1 - b) * x` both read in downstream quadratic rows. -/
def demuxQuadProgram : ClapM 7 Unit := do
  let b ← input 0
  let x ← input 1
  let z ← input 2
  eq0 (← b * (← (← lit 1) - b))
  let y1 ← share (← b * x)
  let y2 ← share (← (← (← lit 1) - b) * x)
  eq0 (← (← y1 * z) - (← x + (← lit 1)))
  eq0 (← (← y2 * x) - (← z + (← lit 1)))

/-- Two quadratic shares with commuted factors and distinct affine offsets. -/
def shiftedCommutedQuadProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s1 ← share (← (← x + (← lit 1)) * (← y + (← lit 2)))
  let s2 ← share (← (← y - (← lit 3)) * (← x + (← lit 5)))
  eq0 (← (← s1 * z) - x)
  eq0 (← (← s2 * z) - y)

/-- Two shifted products feeding `isZero` gates that merge after round-1 quadratic deduction. -/
def quadCascadeGateProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s1 ← share (← (← x + (← lit 1)) * y)
  let s2 ← share (← x * y)
  let _ ← isZero (← s1 - y)
  let o2 ← isZero s2
  eq0 (← (← s1 * z) - x)
  eq0 (← (← s2 * z) - y)
  eq0 (← (← o2 * z) - x)

/-- Wide shifted and commuted quadratic products with 81 homogeneous product terms. -/
def wideShiftedQuadProgram : ClapM 7 Unit := do
  let aSum ← sumInputs7 9
  let mut bSum ← input 1
  for k in List.range 8 do
    bSum ← bSum + (← input (k + 2))
  let s1 ← share (← (← (← lit 1) + aSum) * (← (← lit 2) + bSum))
  let s2 ← share (← (← (← lit 3) * bSum) * (← (← lit 2) * aSum))
  eq0 (← (← s1 * (← input 0)) - (← input 1))
  eq0 (← (← s2 * (← input 0)) - (← input 2))

-- DEMUX complementary products deduce `y2 = x - y1`, drop the duplicate row and wire, and preserve semantics.
example : let inlineNoUF : Passes := { inline := true, duplicates := true, freeRows := true, compact := true }
    countsOf demuxQuadProgram inlineNoUF == (5, 6) &&
    countsOf demuxQuadProgram compacted == (4, 5) &&
    countsOf demuxQuadProgram inlined == (4, 5) &&
    formsOf demuxQuadProgram [5] == [[(2, 1), (4, 6)]] &&
    sameInputs demuxQuadProgram compacted &&
    sameInputs demuxQuadProgram inlined &&
    liftsBack demuxQuadProgram := by
  native_decide

-- Shifted and commuted products deduce `s2 = 4 + 2x + 4y + s1` over `ZMod 7` and reduce rows and wires by 1.
example : countsOf shiftedCommutedQuadProgram {} == (4, 6) &&
    countsOf shiftedCommutedQuadProgram compacted == (3, 5) &&
    formsOf shiftedCommutedQuadProgram [5] == [[(0, 4), (1, 2), (2, 4), (4, 1)]] &&
    sameInputs shiftedCommutedQuadProgram &&
    liftsBack shiftedCommutedQuadProgram := by
  native_decide

-- Round-1 quadratic deduction cascades into round-2 `gateSweep` to merge the two `isZero` gates.
example : gateForms quadCascadeGateProgram [8, 9] == [[(8, 1)], [(9, 1)]] &&
    formsOf quadCascadeGateProgram [5, 8, 9] == [[(2, 6), (4, 1)], [(6, 1)], [(7, 1)]] &&
    sameInputsFast quadCascadeGateProgram &&
    inlineLiftsBackFast quadCascadeGateProgram := by
  native_decide

-- Wide shifted and commuted quadratic products deduce via `QuadKey.quad` and drop the duplicate row in `duplicates`.
example : (compile wideShiftedQuadProgram 10 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (4, 13) &&
    (compile wideShiftedQuadProgram 10 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (3, 12) &&
    (compile wideShiftedQuadProgram 10 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (3, 12) &&
    (checkedWith wideShiftedQuadProgram #[1, 1, 5, 1, 0, 0, 0, 0, 0, 2] #[] Opt.all).toOption.isSome := by
  native_decide

/-! ### Implied-zero factor simplification and cascading dead-unit elimination -/

/-- Implied-zero factor `(x - y)` in a shared product with nonzero `C`. -/
def impliedZeroNonzeroCProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  eq0 (← x - y)
  let s ← share (← (← x - y) * z)
  eq0 (← s - z)

/-- Input equality `x - y = 0` reducing a quadratic factor `(x - y + z) * z = x`. -/
def modLinearInputEqProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  eq0 (← x - y)
  eq0 (← (← (← (← x - y) + z) * z) - x)

/-- Unread `share` and `isZero` chain collapsing completely when dead units cascade. -/
def deadShareIsZeroChainProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s1 ← share (← x * y)
  let o ← isZero s1
  let _ ← share (← o * z)

-- `isZeroProgram` drops its dangling inverse row and wire under `inline` with or without `unionFind`.
example : let inlineNoUF : Passes := { inline := true, duplicates := true, freeRows := true, compact := true }
    countsOf isZeroProgram compacted == (2, 5) &&
    countsOf isZeroProgram inlined == (1, 4) &&
    countsOf isZeroProgram inlineNoUF == (1, 4) &&
    (outputOf isZeroProgram #[2, 2, 0] Opt.all).map (fun (r, w, _, _) ↦ (r, w)) == some (1, 4) &&
    sameInputs isZeroProgram inlined &&
    sameInputs isZeroProgram inlineNoUF &&
    inlineLiftsBack isZeroProgram := by
  native_decide

-- Implied-zero factor with nonzero `C` collapses the quadratic row to `z = 0`.
example : let inlineNoUF : Passes := { inline := true, duplicates := true, freeRows := true, compact := true }
    let rInl := rowsWith impliedZeroNonzeroCProgram inlined
    let rNoUF := rowsWith impliedZeroNonzeroCProgram inlineNoUF
    countsOf impliedZeroNonzeroCProgram inlined == (2, 4) &&
    countsOf impliedZeroNonzeroCProgram inlineNoUF == (2, 4) &&
    rInl.rows.all (fun q ↦ (Opt.linearForm? q.A q.B q.C).isSome) &&
    rNoUF.rows.all (fun q ↦ (Opt.linearForm? q.A q.B q.C).isSome) &&
    (outputOf impliedZeroNonzeroCProgram #[3, 3, 0] Opt.all).map (fun (r, w, _, _) ↦ (r, w)) ==
      some (2, 4) &&
    sameInputs impliedZeroNonzeroCProgram inlined &&
    sameInputs impliedZeroNonzeroCProgram inlineNoUF &&
    inlineLiftsBack impliedZeroNonzeroCProgram := by
  native_decide

-- Modulo-linear factor reduction simplifies `(x - y + z) * z = x` to `z * z = x`.
example : let inlineNoUF : Passes := { inline := true, duplicates := true, freeRows := true, compact := true }
    let termsOf (passes : Passes) :=
      (rowsWith modLinearInputEqProgram passes).rows.foldl (fun acc q ↦ acc + Poly4.rowTerms q) 0
    countsOf modLinearInputEqProgram compacted == (2, 4) &&
    countsOf modLinearInputEqProgram inlined == (2, 4) &&
    countsOf modLinearInputEqProgram inlineNoUF == (2, 4) &&
    termsOf inlined < termsOf compacted &&
    termsOf inlineNoUF < termsOf compacted &&
    (outputOf modLinearInputEqProgram #[4, 4, 2] Opt.all).map (fun (r, w, _, _) ↦ (r, w)) ==
      some (2, 4) &&
    sameInputs modLinearInputEqProgram inlined &&
    sameInputs modLinearInputEqProgram inlineNoUF &&
    inlineLiftsBack modLinearInputEqProgram := by
  native_decide

-- Dead `isZero` pairs and cascading `share` chains collapse under `inline` while `compacted` stays intact.
example : let inlineNoUF : Passes := { inline := true, duplicates := true, freeRows := true, compact := true }
    rowsAfter keptProgram Opt.all == 2 &&
    rowsAfter elimProgram Opt.all == 0 &&
    countsOf deadShareIsZeroChainProgram compacted == (3, 7) &&
    countsOf deadShareIsZeroChainProgram inlined == (0, 4) &&
    countsOf deadShareIsZeroChainProgram inlineNoUF == (0, 4) &&
    (outputOf deadShareIsZeroChainProgram #[2, 3, 4] Opt.all).map (fun (r, w, _, _) ↦ (r, w)) ==
      some (0, 4) &&
    [keptProgram, elimProgram, deadShareIsZeroChainProgram].all fun program ↦
      sameInputsFast program inlined &&
      sameInputsFast program inlineNoUF &&
      inlineLiftsBackFast program := by
  native_decide

/-! ### Interval narrowing and redundant gate elimination -/

private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

/-- `assert_range 2 x` feeding a 4-bit `num2bits` whose high bit is checked against `z`. -/
def narrowNum2bits4Program : ClapM 17 Unit := do
  let x ← liftM (mkVar (p := 17) 0)
  let z ← liftM (mkVar (p := 17) 1)
  Lang.assert_range 2 x
  let b ← Lang.num2bits 4 x
  eq0 (← b[3] - z)

/-- Redundant 4-bit range check after a 2-bit range check on the same input. -/
def redundantRangeProgram : ClapM 17 Unit := do
  let x ← liftM (mkVar (p := 17) 0)
  Lang.assert_range 2 x
  Lang.assert_range 4 x

/-- Sum of two 8-bit inputs decomposed to 16 bits with top bit checked against `c`. -/
def boundedSumProgram : ClapM 65537 Unit := do
  let a ← liftM (mkVar (p := 65537) 0)
  let b ← liftM (mkVar (p := 65537) 1)
  let c ← liftM (mkVar (p := 65537) 2)
  Lang.assert_range 8 a
  Lang.assert_range 8 b
  let bits ← Lang.num2bits 16 (← a + b)
  eq0 (← bits[15] - c)

/-- Sum of two 8-bit inputs decomposed to 16 bits with both bit 0 and bit 15 observed. -/
def boundedSumObservedLowProgram : ClapM 65537 Unit := do
  let a ← liftM (mkVar (p := 65537) 0)
  let b ← liftM (mkVar (p := 65537) 1)
  let c ← liftM (mkVar (p := 65537) 2)
  let d ← liftM (mkVar (p := 65537) 3)
  Lang.assert_range 8 a
  Lang.assert_range 8 b
  let bits ← Lang.num2bits 16 (← a + b)
  eq0 (← bits[15] - c)
  eq0 (← bits[0] - d)

/-- Statically true 8-bit `lessThan` on a 4-bit range-checked input. -/
def staticLessThanProgram : ClapM 1031 Unit := do
  let a ← liftM (mkVar (p := 1031) 0)
  Lang.assert_range 4 a
  let lt ← Lang.lessThan 8 a (← Lang.mkF 20)
  Lang.assert lt

/-- Statically true 8-bit `lessThan` bound to an output input wire. -/
def staticLessThanOutProgram : ClapM 1031 Unit := do
  let a ← liftM (mkVar (p := 1031) 0)
  let out ← liftM (mkVar (p := 1031) 1)
  Lang.assert_range 4 a
  let lt ← Lang.lessThan 8 a (← Lang.mkF 20)
  eq0 (← lt - out)

/-- Strictly nonzero `isZero (x + 2)` over `ZMod 7` with `x ∈ [0, 1]`. -/
def nonzeroIsZero7Program : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let _ ← input 2
  Lang.assert_range 1 x
  let o ← isZero (← x + (← lit 2))
  eq0 (← o - y)

/-- Out-of-range equality `eq c 300` on an 8-bit byte over `ZMod 65537`. -/
def outOfRangeEqProgram : ClapM 65537 Unit := do
  let c ← liftM (mkVar (p := 65537) 0)
  let y ← liftM (mkVar (p := 65537) 1)
  Lang.assert_range 8 c
  let o ← Lang.eq c (← Lang.mkF 300)
  eq0 (← o - y)

/-- Nonnegative zero sum `x + 2 * y = 0` on booleans `x, y ∈ [0, 1]` over `ZMod 7`. -/
def zeroSumSqueezeProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  Lang.assert_range 1 x
  Lang.assert_range 1 y
  eq0 (← x + (← (← lit 2) * y))
  eq0 (← x - z)

/-- Wraparound regression over `ZMod 7` where `x, y ∈ [0, 3]` allows `x + y + 2 ≡ 0 mod 7`. -/
def wraparoundIsZeroProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  Lang.assert_range 2 x
  Lang.assert_range 2 y
  let o ← isZero (← (← x + y) + (← lit 2))
  eq0 (← o - z)

-- Narrowing and redundant range checks collapse `num2bits 4 x` and `num2bits 16 (a + b)`.
example : (compile narrowNum2bits4Program 2 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (9, 9) &&
    (compile narrowNum2bits4Program 2 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (3, 4) &&
    (checkedWith narrowNum2bits4Program #[3, 0] #[] Opt.all).toOption.isSome &&
    (compile redundantRangeProgram 1 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (8, 8) &&
    (compile redundantRangeProgram 1 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (2, 3) &&
    (checkedWith redundantRangeProgram #[3] #[] Opt.all).toOption.isSome := by
  native_decide

-- Bounded sum `a + b ∈ [0, 510] < 2^9` narrows `num2bits 16` to 9 rows when low bits are observed,
-- and drops the entire remaining `num2bits` gate when only bit 15 is observed.
example : (compile boundedSumProgram 3 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (36, 36) &&
    (compile boundedSumProgram 3 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (32, 32) &&
    (compile boundedSumProgram 3 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (17, 18) &&
    (checkedWith boundedSumProgram #[255, 255, 0] #[] Opt.all).toOption.isSome &&
    (compile boundedSumObservedLowProgram 4 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (32, 32) &&
    (compile boundedSumObservedLowProgram 4 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (27, 27) &&
    (checkedWith boundedSumObservedLowProgram #[255, 254, 0, 1] #[] Opt.all).toOption.isSome := by
  native_decide

-- Statically decided `lessThan 8 a 20` on 4-bit `a` drops its entire `num2bits` gate via `applyDeadNum2bits`.
example : (compile staticLessThanProgram 1 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (16, 15) &&
    (compile staticLessThanProgram 1 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (12, 12) &&
    (compile staticLessThanProgram 1 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (4, 5) &&
    (checkedWith staticLessThanProgram #[15] #[] Opt.all).toOption.isSome &&
    (compile staticLessThanOutProgram 2 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (16, 16) &&
    (compile staticLessThanOutProgram 2 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (5, 6) &&
    (checkedWith staticLessThanOutProgram #[15, 1] #[] Opt.all).toOption.isSome := by
  native_decide

-- Strictly nonzero `isZero` resolves `o = 0` and drops its dead inverse row and wire.
example : countsOf nonzeroIsZero7Program compacted == (3, 5) &&
    countsOf nonzeroIsZero7Program inlined == (2, 4) &&
    (checkedWith nonzeroIsZero7Program #[1, 0, 0] #[] Opt.all).toOption.isSome &&
    (compile outOfRangeEqProgram 2 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (12, 13) &&
    (compile outOfRangeEqProgram 2 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (10, 11) &&
    (compile outOfRangeEqProgram 2 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (9, 10) &&
    (checkedWith outOfRangeEqProgram #[255, 0] #[] Opt.all).toOption.isSome := by
  native_decide

-- Zero-sum squeeze linearizes both bit rows, and wraparound over `ZMod 7` does not force `o = 0`.
example : (rowsWith zeroSumSqueezeProgram inlined).rows.all
      (fun q ↦ (Opt.linearForm? q.A q.B q.C).isSome) &&
    countsOf wraparoundIsZeroProgram inlined == countsOf wraparoundIsZeroProgram compacted &&
    (checkedWith wraparoundIsZeroProgram #[3, 2, 1] #[] Opt.all).toOption.isSome &&
    [nonzeroIsZero7Program, zeroSumSqueezeProgram, wraparoundIsZeroProgram].all fun program ↦
      sameInputsFast program inlined && inlineLiftsBackFast program := by
  native_decide

/-! ### Bilinear distributive factoring -/

/-- Check exact input acceptance agreement between a constraint system and compiled R1CS over `ZMod 7`. -/
private def samePreSpecInputs (program : ClapM 7 Unit) [HasTrace program] (nIn : ℕ)
    (passes : Passes) : Bool :=
  let (((_, circuit), _), σ) := ClapM.run program nIn {}
  let cs := circuit.toCs σ nIn
  match compile program nIn 0 passes with
  | .error _ => false
  | .ok r1cs =>
    let rowHolds (w : Array (ZMod 7)) (c : Serialize.Constraint) : Bool :=
      let eval (ts : Array (UInt32 × ℕ)) : ZMod 7 :=
        ts.foldl (fun acc (i, k) ↦ acc + (k : ZMod 7) * w[i.toNat]?.getD 0) 0
      eval c.termsA * eval c.termsB == eval c.termsC
    (assignments nIn).all fun vals ↦
      let inp := vals.toArray
      let w := #[1] ++ inp
      cs.runSpec inp == r1cs.constraints.all (rowHolds w)

/-- Non-boolean distributive sum `s * x + s * y = z` without shares. -/
def nonBoolDistribProgram : ClapM 7 Unit := do
  let s ← input 0
  let x ← input 1
  let y ← input 2
  let z ← input 3
  let sx ← s * x
  let sy ← s * y
  eq0 (← (← sx + sy) - z)

/-- Non-boolean multiplexer cancellation `(1 - s) * x + s * x = z` without shares. -/
def nonBoolMuxCancelProgram : ClapM 7 Unit := do
  let s ← input 0
  let x ← input 1
  let z ← input 2
  let one ← lit 1
  let ns ← one - s
  let t1 ← ns * x
  let t2 ← s * x
  eq0 (← (← t1 + t2) - z)

/-- Build a linear combination over `count` consecutive inputs starting at `start` with nonzero weights modulo 7. -/
private def wideSumRange (start count shift : ℕ) : ClapM 7 (HashConsM.BoundRef 7) := do
  let mut acc ← lit 0
  for i in List.range count do
    let w : ZMod 7 := (((i + shift) % 6 + 1 : ℕ) : ZMod 7)
    let v ← input (start + i)
    let term ← (← lit w) * v
    acc ← acc + term
  return acc

/-- Wide pre-lowering distributive assertion `(A * B₁ + A * B₂) - z = 0` with 225 cross monomials. -/
def widePreDistribProgram : ClapM 7 Unit := do
  let a ← wideSumRange 0 15 0
  let b1 ← wideSumRange 15 15 1
  let b2 ← wideSumRange 15 15 2
  let z ← input 30
  let ab1 ← a * b1
  let ab2 ← a * b2
  eq0 (← (← ab1 + ab2) - z)

/-- Wide pre-lowering non-boolean cancellation `((1 - s) * WideL + s * WideL) - z = 0` with 130 terms. -/
def widePreMuxCancelProgram : ClapM 7 Unit := do
  let s ← input 0
  let wideL ← wideSumRange 1 130 1
  let z ← input 131
  let ns ← (← lit 1) - s
  let t1 ← ns * wideL
  let t2 ← s * wideL
  eq0 (← (← t1 + t2) - z)

/-- Shared distributive sum feeding a downstream multiplication so `mulOccs` breaks the pivot tie. -/
def sharedDistribMulPivotProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let s1 ← share (← x * y)
  let s2 ← share (← x * z)
  let u ← share (← s1 + s2)
  eq0 (← (← u * z) - x)

/-- Wide post-lowering shared distributive factoring with 225 cross monomials. -/
def wideSharedDistribProgram : ClapM 7 Unit := do
  let a ← wideSumRange 0 15 0
  let b1 ← wideSumRange 15 15 1
  let b2 ← wideSumRange 15 15 2
  let z ← input 30
  let s1 ← share (← a * b1)
  let s2 ← share (← a * b2)
  eq0 (← (← s1 + s2) - z)

-- Non-boolean distributive assertions fail without `inline`, compile to 1 row with it, and keep exact semantics.
example : (compile nonBoolDistribProgram 4 0 {}).toOption.isNone &&
    (compile nonBoolDistribProgram 4 0 onlyCfold).toOption.isNone &&
    (compile nonBoolDistribProgram 4 0 onlyInline).toOption.map (·.constraints.size) == some 1 &&
    (compile nonBoolDistribProgram 4 0 Opt.all).toOption.map (·.constraints.size) == some 1 &&
    samePreSpecInputs nonBoolDistribProgram 4 onlyInline &&
    samePreSpecInputs nonBoolDistribProgram 4 Opt.all &&
    compiledMessage nonBoolMuxCancelProgram {} != "ok" &&
    compiledMessage nonBoolMuxCancelProgram onlyCfold != "ok" &&
    (compile nonBoolMuxCancelProgram 3 0 onlyInline).toOption.map (·.constraints.size) == some 1 &&
    (compile nonBoolMuxCancelProgram 3 0 Opt.all).toOption.map (·.constraints.size) == some 1 &&
    samePreSpecInputs nonBoolMuxCancelProgram 3 onlyInline &&
    samePreSpecInputs nonBoolMuxCancelProgram 3 Opt.all := by
  native_decide

-- Wide pre-lowering distributive factoring (225 monomials) and non-boolean cancellation (130 monomials) compile to 1 row.
example : let ones30 : Array (ZMod 7) := Array.replicate 30 1
    let ones131 : Array (ZMod 7) := Array.replicate 131 1
    let sumRange (count shift : ℕ) : ZMod 7 :=
      (List.range count).foldl (fun acc i ↦ acc + (((i + shift) % 6 + 1 : ℕ) : ZMod 7)) 0
    let zDist := sumRange 15 0 * (sumRange 15 1 + sumRange 15 2)
    let zMux := sumRange 130 1
    (compile widePreDistribProgram 31 0 {}).toOption.isNone &&
    (compile widePreDistribProgram 31 0 onlyCfold).toOption.isNone &&
    (compile widePreDistribProgram 31 0 onlyInline).toOption.map (·.constraints.size) == some 1 &&
    (compile widePreDistribProgram 31 0 Opt.all).toOption.map (·.constraints.size) == some 1 &&
    (checkedWith widePreDistribProgram (ones30.push zDist) #[] Opt.all).toOption.isSome &&
    (checkedWith widePreDistribProgram (ones30.push (zDist + 1)) #[] Opt.all).toOption.isNone &&
    (compile widePreMuxCancelProgram 132 0 {}).toOption.isNone &&
    (compile widePreMuxCancelProgram 132 0 onlyCfold).toOption.isNone &&
    (compile widePreMuxCancelProgram 132 0 onlyInline).toOption.map (·.constraints.size) == some 1 &&
    (compile widePreMuxCancelProgram 132 0 Opt.all).toOption.map (·.constraints.size) == some 1 &&
    (checkedWith widePreMuxCancelProgram (ones131.push zMux) #[] Opt.all).toOption.isSome &&
    (checkedWith widePreMuxCancelProgram (ones131.push (zMux + 1)) #[] Opt.all).toOption.isNone := by
  native_decide

-- Post-lowering `mulOccs` pivot tie-breaking plus distributive inlining shrinks 4 rows and 3 aux wires to 2 rows and 1 aux wire.
example : countsOf sharedDistribMulPivotProgram {} == (4, 7) &&
    countsOf sharedDistribMulPivotProgram inlined == (2, 5) &&
    (compile sharedDistribMulPivotProgram 3 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (2, 5) &&
    sameInputs sharedDistribMulPivotProgram inlined &&
    sameInputs sharedDistribMulPivotProgram Opt.all &&
    inlineLiftsBack sharedDistribMulPivotProgram := by
  native_decide

-- Wide 15x15 post-lowering shared distributive factoring collapses 3 rows and 2 aux wires to 1 row and 0 aux wires.
example : let ones30 : Array (ZMod 7) := Array.replicate 30 1
    let sumRange (count shift : ℕ) : ZMod 7 :=
      (List.range count).foldl (fun acc i ↦ acc + (((i + shift) % 6 + 1 : ℕ) : ZMod 7)) 0
    let zDist := sumRange 15 0 * (sumRange 15 1 + sumRange 15 2)
    (compile wideSharedDistribProgram 31 0 {}).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (3, 34) &&
    (compile wideSharedDistribProgram 31 0 compacted).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (2, 33) &&
    (compile wideSharedDistribProgram 31 0 Opt.all).toOption.map
      (fun r ↦ (r.constraints.size, r.header.nWires.toNat)) == some (1, 32) &&
    (checkedWith wideSharedDistribProgram (ones30.push zDist) #[] Opt.all).toOption.isSome &&
    (checkedWith wideSharedDistribProgram (ones30.push (zDist + 1)) #[] Opt.all).toOption.isNone := by
  native_decide

/-! ## Selecting passes -/

example : (byNames ["cfold"]).toOption == some onlyCfold := by native_decide
example : (byNames ["inline"]).toOption == some onlyInline := by native_decide
example : (byNames ["freeRows", "compact", "duplicates", "inline", "unionFind", "cfold"]).toOption ==
    some Opt.all := by native_decide
example : (byNames ["unionFind", "unionFind"]).toOption == some { unionFind := true } := by
  native_decide
example : (byNames []).toOption == some {} := by native_decide
example : [byNames ["unshare"], byNames ["unionFind:cap=8"], byNames [""]].map (fun r ↦
      match r with
      | .ok _ => "ok"
      | .error e => e) ==
    ["unshare", "unionFind:cap=8", ""].map fun name ↦ s!"unknown pass {name}, the passes are \
      cfold, unionFind, inline, duplicates, freeRows and compact" := by
  native_decide

end Clap.Test.R1CS.Opt
