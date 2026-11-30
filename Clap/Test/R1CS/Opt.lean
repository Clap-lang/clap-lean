import Clap.Compiler.Compile
import Clap.Test.R1CS.Pipeline

/-!
# Optimization passes

`cfold` on small systems, `unionFind` and its methods, `duplicates`, `freeRows` and `compact` on
small programs, over `ZMod 7`.
-/

namespace Clap.Test.R1CS.Opt

open HashConsM
open Clap.ConstraintSystem
open Clap.Opt
open Clap.Test.R1CS.Pipeline

def foldedOf (inputs : Array TestExpr) : List String :=
  let (cs, _) := cfold.run (sourceOf inputs)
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
example : (cfold.run (sourceOf #[x * y - z, (x * y) * 1 - z * (0 + 1)])).1.eq0s.toList.eraseDups.length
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
    cs.σ.exprs.isPrefixOf (cfold.run cs).1.σ.exprs := by native_decide
example : (cfold.run (sourceOf #[x * y - z, x + (y - z)])).1.eq0s ==
    (sourceOf #[x * y - z, x + (y - z)]).eq0s := by native_decide

/-! ## Every foldable node is folded -/

example : !Cfold.isNormal (sourceOf corpus) := by native_decide
example : Cfold.isNormal (cfold.run (sourceOf corpus)).1 := by native_decide
-- A closed assertion becomes one constant node.
example : let cs := (cfold.run (sourceOf #[(1 + 2) * (3 - 3) + 4 * 2, 5 - 5, (2 * 3 + 1) * x])).1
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
    let out := (cfold.run cs).1
    traces.all fun values ↦ out.runSpec values == cs.runSpec values := by
  native_decide

-- A trace without slot 5 rejects `0 * v5` before the fold and accepts it after.
example : (sourceOf #[0 * v]).runSpec #[1, 2, 3] == false := by native_decide
example : (cfold.run (sourceOf #[0 * v])).1.runSpec #[1, 2, 3] == true := by native_decide

/-! ## Lowering -/

/-- The R1CS rows of a system over three slots. -/
def rowsOf (cs : ConstraintSystem 7) : Option (Array Serialize.Constraint) :=
  (cs.quadraticToR1CS 3 0 3).toOption.map (·.r1cs.constraints)

-- A system that lowers without the fold lowers to the same rows with it.
example : corpus.all fun e ↦
    let cs := sourceOf #[e]
    (rowsOf cs).all (some · == rowsOf (cfold.run cs).1) := by native_decide

-- The lowering reports the sites under a factor `0`, the folded node is `0`.
example : (rowsOf (sourceOf #[0 * ((x * y) * z)])).isNone := by native_decide
example : (rowsOf (cfold.run (sourceOf #[0 * ((x * y) * z)])).1).isSome := by native_decide

/-! ## Unusual systems -/

-- A root outside the heap keeps the system, so the lowering still names that root.
example : let cs := sourceOf #[(x * y) * (1 + 1)]
    let bad : ConstraintSystem 7 := ⟨cs.eq0s.push cs.σ.size, cs.σ⟩
    (cfold.run bad).1.eq0s == bad.eq0s && (rowsOf (cfold.run bad).1).isNone := by
  native_decide

/-- `v0 * v0` twice. -/
def dupProducts : HashConsSt 7 :=
  HashConsSt.ofExprs #[.v 0, .binary_op 0 0 .mul, .binary_op 0 0 .mul] (by decide)

-- A heap with equal nodes looks each node up, so a repeat folds to its first copy.
example : (cfold.run ⟨#[1, 2], dupProducts⟩).1.eq0s == #[1, 1] := by native_decide

/-! ## `compile` with passes -/

-- The messages of programs that cfold does not change.
example : compiledMessage cubicProgram [cfold] == compiledMessage cubicProgram [] := by
  native_decide
example : compiledMessage plainCubicProgram [cfold] == compiledMessage plainCubicProgram [] := by
  native_decide
example : compiledMessage dotProgram [cfold] == compiledMessage dotProgram [] := by native_decide
example : compiledMessage sharedProgram [cfold] == "ok" := by native_decide

/-- R1CS rows and witness of `program` on `inputs`, or the message. -/
def compiledWith (program : ClapM 7 Unit) [HasTrace program] (passes : List (Pass 7))
    (inputs : Array (ZMod 7) := #[2, 3, 4]) :
    String × Option (Array Serialize.Constraint × Array Nat) :=
  match compileWithWitness program inputs #[] passes with
  | .ok (r1cs, w) => ("ok", some (r1cs.constraints, w.elements))
  | .error message => (message, none)

example : [compiledWith sharedProgram [cfold] == compiledWith sharedProgram [],
    compiledWith dotSharedProgram [cfold] == compiledWith dotSharedProgram [],
    compiledWith chainProgram [cfold] == compiledWith chainProgram [],
    compiledWith mulThreeCaller [cfold] == compiledWith mulThreeCaller [],
    compiledWith loopProgram [cfold] == compiledWith loopProgram [],
    compiledWith bitsProgram [cfold] == compiledWith bitsProgram [],
    compiledWith isZeroProgram [cfold] == compiledWith isZeroProgram [],
    compiledWith isZeroSharedProgram [cfold] == compiledWith isZeroSharedProgram []].all id := by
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
    compiledMessage foldedSiteProgram [cfold] == lines ([needHeader 1,
      "• product with a quadratic factor: e6 := v0 * v1 * 1 * v2"] ++
      framed line 2 "foldedSiteProgram" "let xyz ← xy1 * z" (path := file) [
        s!"gate 0 (eq0) emitted at {file}:{line + 1}:2: eq0 xyz",
        s!"share e4 := v0 * v1, built at {file}:{line - 2}:2: let xy ← x * y"]) := by
  native_decide

/-! ## Union-find, droppers and compaction -/

private instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

def input (i : ℕ) : ClapM 7 (BoundRef 7) := liftM (mkVar (p := 7) i)
def lit (k : ZMod 7) : ClapM 7 (BoundRef 7) := liftM (mkConstant (p := 7) k)

/-- The unionFind config, then the droppers that run after it. -/
structure Setup where
  uf : UnionFind.Config := {}
  dup : Option Duplicates.Config := some {}
  free : Bool := true

/-- The passes of `setup`, in order. -/
def Setup.passes {p : ℕ} [Fact (Nat.Prime p)] (setup : Setup) : List (Pass p) :=
  [UnionFind.pass setup.uf] ++ (setup.dup.map (Duplicates.pass ·)).toList ++
    (if setup.free then [freeRows] else [])

/-- The union-find preset, repeated gates, constant gates and simple rows, then duplicate rows. -/
def unionFindPreset : Setup := { uf := .unionFind, dup := some { key := .normal }, free := false }

def presetPasses {p : ℕ} [Fact (Nat.Prime p)] : List (Pass p) := unionFindPreset.passes

/-- unionFind, duplicates and freeRows with their defaults. -/
def defaultPasses {p : ℕ} [Fact (Nat.Prime p)] : List (Pass p) := [unionFind, duplicates, freeRows]

/-- Rows, wires, labels and witness of `program` on `inputs` with `passes`. -/
def outputOf {p : ℕ} [Fact (Nat.Prime p)] (program : ClapM p Unit) [HasTrace program]
    (inputs : Array (ZMod p)) (passes : List (Pass p)) : Option (ℕ × ℕ × List ℕ × List ℕ) :=
  (compileWithWitness program inputs #[] passes).toOption.map fun (r, w) ↦
    (r.constraints.size, r.header.nWires.toNat, r.wireToLabelMap.toList.map (·.toNat),
      w.elements.toList)

/-- The wires the rows of `program` mention with `passes`. -/
def wiresIn (program : ClapM 7 Unit) [HasTrace program] (inputs : Array (ZMod 7))
    (passes : List (Pass 7)) : List ℕ :=
  match compileWithWitness program inputs #[] passes with
  | .ok (r, _) => (r.constraints.toList.flatMap fun c ↦
      (c.termsA ++ c.termsB ++ c.termsC).toList.map (·.1.toNat)).eraseDups
  | .error _ => []

/-- The lines of a message after the first, which names the failing row. -/
def why (message : String) : List String :=
  (message.splitOn "\n").drop 1

/-- The source and the lowered rows of `program` over three inputs. -/
def loweredOf (program : ClapM 7 Unit) : Source 7 × Rows 7 :=
  let circuit := circuitOf program
  let cs := constraintsOf program
  let numVars := circuit.numVars 3
  ({ circuit, cs }, ⟨numVars + 1, 3, (lowerRows cs 3 0 numVars).toOption.getD #[]⟩)

def statsOf (program : ClapM 7 Unit) (config : UnionFind.Config := .unionFind) :
    UnionFind.Stats :=
  let (source, rows) := loweredOf program
  (UnionFind.build config source rows).2

/-- Rows and wires after `setup` and compaction. -/
def countsOf (program : ClapM 7 Unit) (setup : Setup) : ℕ × ℕ :=
  let (source, rows) := loweredOf program
  let (out, _) := Compact.run (runRows setup.passes source rows).1
  (out.rows.size, out.numWires)

def rowsAfter (program : ClapM 7 Unit) (setup : Setup) : ℕ :=
  (countsOf program setup).1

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
example : (statsOf repeatsProgram).merges == #[(1, 0), (3, 2), (5, 4)] := by native_decide
example : (statsOf repeatsProgram { UnionFind.Config.unionFind with operands := .refs }).merges ==
    #[(1, 0), (3, 2)] := by
  native_decide

-- Half the rows go, the witness is kept, and compaction drops the copies' wires.
example : [outputOf repeatsProgram #[0, 3, 3] [], outputOf repeatsProgram #[0, 3, 3] presetPasses,
    outputOf repeatsProgram #[0, 3, 3] (presetPasses ++ [compact])] == [
    some (14, 14, List.range 14, [1, 0, 3, 3, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1]),
    some (7, 14, List.range 14, [1, 0, 3, 3, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1]),
    some (7, 9, [0, 1, 2, 3, 4, 5, 8, 9, 12], [1, 0, 3, 3, 0, 1, 1, 1, 1])] := by
  native_decide

-- The second isZero's inverse and flag, the second num2bits's bits and the second share are in
-- no row, and the first copies' are.
example : let wires := wiresIn repeatsProgram #[0, 3, 3] presetPasses
    [6, 7, 10, 11, 13].all (!wires.contains ·) && [4, 5, 8, 9, 12].all wires.contains := by
  native_decide

-- cfold first changes nothing.
example : outputOf repeatsProgram #[0, 3, 3] (cfold :: presetPasses ++ [compact]) ==
    outputOf repeatsProgram #[0, 3, 3] (presetPasses ++ [compact]) := by native_decide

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

-- The isZero, num2bits and share on constants become their values, and the first eq0 is on
-- constants then. The share of x times bit 0 becomes x, so the second eq0 repeats the first and
-- only x = 4 is left. The eq0 gates have no wires, so the stats do not list them.
example : let stats := statsOf constantsProgram
    stats.constants == #[0, 1, 2] && stats.merges == #[] && stats.equalities == #[6] := by
  native_decide
example : outputOf constantsProgram #[4, 0, 0] (presetPasses ++ [compact]) ==
    some (1, 4, [0, 1, 2, 3], [1, 4, 0, 0]) := by native_decide

/-- `fpmul 4 2` on constant limbs and an assertion that its first limb is the input. -/
def constantFpmulProgram : ClapM 65537 Unit := do
  let x ← liftM (mkVar (p := 65537) 0)
  let lit (k : ZMod 65537) : ClapM 65537 (BoundRef 65537) := liftM (mkConstant (p := 65537) k)
  let r ← fpmul 4 2 #v[← lit 8, ← lit 12] #v[← lit 6, ← lit 9] #v[← lit 11, ← lit 15]
  eq0 (← r[0] - x)

-- The witness step computes the fpmul on constants, and its 94 rows go.
example : outputOf constantFpmulProgram #[3] (presetPasses ++ [compact]) ==
    some (1, 2, [0, 1], [1, 3]) := by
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
example : outputOf constantFpmulAfterLits #[3] (presetPasses ++ [compact]) ==
    some (1, 2, [0, 1], [1, 3]) := by
  native_decide

/-- A range check of a constant out of range and a false assertion on a constant. -/
def closedFalseProgram : ClapM 7 Unit := do
  let x ← input 0
  let _ ← num2bits 2 (← lit 5)
  eq0 (← lit 3)
  eq0 (← x - (← lit 1))

-- One false row on constants stays, so the R1CS accepts no input.
example : (compile closedFalseProgram 3 0 (presetPasses ++ [compact])).toOption.map
    (·.constraints.size) == some 2 := by native_decide
example : why (witnessError closedFalseProgram #[1, 0, 0] #[] (presetPasses ++ [compact])) ==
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

-- Once u is 3, the last row is an equality too.
example : (statsOf rowEqualityProgram).equalities == #[2, 4, 5] := by native_decide
example : (outputOf rowEqualityProgram #[0, 3, 0] (presetPasses ++ [compact])).map (·.1) ==
    some 3 := by
  native_decide

/-- The same assertion between two inputs three times, scaled. -/
def scaledProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  eq0 (← x - y)
  eq0 (← y - x)
  eq0 (← (← (← lit 2) * x) - (← (← lit 2) * y))

-- An equality of two inputs keeps its row, once.
example : outputOf scaledProgram #[3, 3, 0] (presetPasses ++ [compact]) ==
    some (1, 4, [0, 1, 2, 3], [1, 3, 3, 0]) := by native_decide

/-! ### The old pass's unsound drops -/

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

example : outputOf rangeThenZero #[0, 0, 0] (presetPasses ++ [compact]) ==
    outputOf rangeThenZero #[0, 0, 0] [] := by native_decide
-- The bit and the share become the inputs they equal, and the rows on the inputs stay.
example : (outputOf bitThenShare #[0, 0, 0] (presetPasses ++ [compact])).map (·.1) == some 3 := by
  native_decide

/-! ### Same inputs accepted -/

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
def sameInputs (program : ClapM 7 Unit) (passes : List (Pass 7)) : Bool :=
  let (source, rows) := loweredOf program
  let (out, _) := runRows passes source rows
  (assignments 3).all fun inputs ↦ accepts rows inputs == accepts out inputs

/-- Every witness of the rows after `setup` and compaction, taken back through compaction, the
free rows and the substitution, satisfies the rows before, with the same inputs. -/
def liftsBack (program : ClapM 7 Unit) (setup : Setup) : Bool :=
  let (source, rows) := loweredOf program
  let (θ, _) := UnionFind.build setup.uf source rows
  let (beforeFree, _) := runRows (Setup.passes { setup with free := false }) source rows
  let reduced := if setup.free then (FreeRows.run beforeFree).1 else beforeFree
  let (out, _) := Compact.run reduced
  (assignments (out.numWires - 1)).all fun values ↦
    let w := Compact.embed reduced (wires values)
    let w := if setup.free then FreeRows.extend beforeFree w else w
    let w := fun i ↦ evalCoeffs w (θ.apply i)
    !holds out (wires values) || (holds rows w && (List.range 4).all fun i ↦ w i == wires values i)

/-- Two copies of `isZero x` asserted equal. -/
def twoIsZero : ClapM 7 Unit := do
  let x ← input 0
  let o1 ← isZero x
  let o2 ← isZero x
  eq0 (← o1 - o2)

example : [rangeThenZero, bitThenShare, twoIsZero].all
    (sameInputs · (presetPasses ++ [compact])) := by
  native_decide

-- Every witness of the rows after the pass and compaction, put back on the input wires and through
-- the substitution, satisfies the rows before, with the same inputs.
example : liftsBack twoIsZero unionFindPreset && (loweredOf twoIsZero).2.numWires == 8 &&
    (countsOf twoIsZero unionFindPreset).2 == 6 := by native_decide

/-! ### Messages -/

-- A failure is shown at the first row before the passes that the witness fails.
example : [witnessError repeatsProgram #[0, 3, 2] #[],
    witnessError constantsProgram #[3, 0, 0] #[],
    witnessError rowEqualityProgram #[2, 1, 6] #[], witnessError rangeThenZero #[1, 0, 0] #[],
    witnessError bitThenShare #[0, 1, 0] #[], witnessError fpmulProgram (fpmulInputs 4) #[5]].map why ==
    [witnessError repeatsProgram #[0, 3, 2] #[] (defaultPasses ++ [compact]),
    witnessError constantsProgram #[3, 0, 0] #[] (defaultPasses ++ [compact]),
    witnessError rowEqualityProgram #[2, 1, 6] #[] (defaultPasses ++ [compact]),
    witnessError rangeThenZero #[1, 0, 0] #[] (defaultPasses ++ [compact]),
    witnessError bitThenShare #[0, 1, 0] #[] (defaultPasses ++ [compact]),
    witnessError fpmulProgram (fpmulInputs 4) #[5] (defaultPasses ++ [compact])].map why := by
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
    [[], [cfold], (defaultPasses ++ [compact]), (cfold :: defaultPasses ++ [compact])].map
      (witnessError rowAfterRepeatProgram #[1, 1, 2] #[] ·) ==
    [message "row 5", message "row 5", message "row 5 before the passes, row 3 after them",
      message "row 5 before the passes, row 3 after them"] := by
  native_decide

/-- Bits asserted to be 1, which the generated bits of 0 are not, though the bits of 7 are. -/
def bitsAllOne : ClapM 7 Unit := do
  let x ← input 0
  let b ← num2bits 3 x
  eq0 (← b[0] - (← lit 1))
  eq0 (← b[1] - (← lit 1))
  eq0 (← b[2] - (← lit 1))

-- The passes replace the bits by 1 and drop the row the witness fails, which is still shown.
example : let message := witnessError bitsAllOne #[0, 0, 0] #[] (defaultPasses ++ [compact])
    message.startsWith "the witness does not satisfy row 4 before the passes, which drop it:" &&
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
    compiledMessage program (cfold :: defaultPasses ++ [compact]) ==
      compiledMessage program [cfold] := by
  native_decide

/-! ### Programs without repeats -/

-- Without repeats or equalities the R1CS and witness are kept.
example : [compiledWith sharedProgram (presetPasses ++ [compact]) == compiledWith sharedProgram [],
    compiledWith dotSharedProgram (presetPasses ++ [compact]) #[1, 3, 2] ==
      compiledWith dotSharedProgram [] #[1, 3, 2],
    compiledWith bitsProgram (presetPasses ++ [compact]) #[5, 0, 0] ==
      compiledWith bitsProgram [] #[5, 0, 0],
    compiledWith linearProgram (presetPasses ++ [compact]) #[1, 2, 3] ==
      compiledWith linearProgram [] #[1, 2, 3],
    compiledWith productProgram (presetPasses ++ [compact]) #[2, 3, 6] ==
      compiledWith productProgram [] #[2, 3, 6]].all id := by
  native_decide

-- Assertions on gate outputs replace them, and every row still holds.
example : [(compiledWith chainProgram (presetPasses ++ [compact]) #[2, 3, 2]).1,
    (compiledWith isZeroProgram (presetPasses ++ [compact]) #[2, 2, 0]).1,
    (compiledWith isZeroSharedProgram (presetPasses ++ [compact]) #[0, 3, 0]).1] ==
    ["ok", "ok", "ok"] := by
  native_decide
example : (compileWithWitness fpmulProgram (fpmulInputs 3) #[5]
    (presetPasses ++ [compact])).toOption.map
    (fun (r, w) ↦ (r.constraints.size, w.elements.size)) == some (92, 88) := by native_decide

/-! ### Each pass on its own -/

/-- Rows over ONE and two inputs with unsorted, repeated and zero terms. -/
def messyRows : Rows 7 := ⟨3, 2, #[
  ⟨[(2, 1), (1, 1), (2, 0)], [(0, 1)], []⟩,
  ⟨[(1, 2), (2, 2)], [(0, 1)], []⟩,
  ⟨[(1, 1), (1, 3)], [(0, 1)], [(2, 1), (0, 1)]⟩]⟩

def emptySource : Source 7 := { circuit := #[], cs := sourceOf #[] }

-- The union-find preset puts each row in order and drops the scaled copy.
example : let (out, origin) := runRows presetPasses emptySource messyRows
    !Duplicates.isNormal messyRows && Duplicates.isNormal out && out.rows.size == 2 &&
      (List.range 2).map origin.row == [0, 2] &&
      out.rows.toList.map (fun q ↦ (key q.A, key q.C)) ==
        [([(1, 1), (2, 1)], []), ([(1, 4)], [(0, 1), (2, 1)])] := by
  native_decide

-- Compaction keeps ONE and the inputs, and leaves no wire past them out of every row.
example : [repeatsProgram, constantsProgram, rowEqualityProgram, twoIsZero].all fun program ↦
    let (source, rows) := loweredOf program
    let (reduced, _) := runRows presetPasses source rows
    let (out, origin) := runRows (presetPasses ++ [compact]) source rows
    Compact.isNormal out && (List.range 4).all (fun i ↦ origin.wire i == i) &&
      (reduced.numWires == out.numWires || !Compact.isNormal reduced) := by
  native_decide

/-! ## Methods of unionFind, duplicates and freeRows

Each method alone, the default with the method switched off, and pairs. -/

/-- Only the finders `f` switches on, then the droppers `dup` and `free`. -/
def methods (f : UnionFind.Config → UnionFind.Config)
    (dup : Option Duplicates.Config := some { key := .normal }) (free : Bool := false) : Setup :=
  let off : UnionFind.Config :=
    { repeated := false, constants := false, overlap := false, rowEqualities := false,
      elimination := false }
  { uf := f off, dup, free }

def eliminationOnly := methods ({ · with elimination := true })
def polyKeysOnly := methods ({ · with repeated := true, operands := .poly })
def linearKeysOnly := methods ({ · with repeated := true, operands := .linear })
def polyRowsOnly := methods id (some { key := .poly })
def normalRowsOnly := methods id
def freeRowsOnly := methods id none true
def overlapOnly := methods ({ · with overlap := true })
def repeatedOverlap := methods ({ · with repeated := true, overlap := true })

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
example : [rowsAfter elimProgram eliminationOnly,
    rowsAfter elimProgram { uf := { elimination := false } }, rowsAfter elimProgram {}] ==
    [2, 3, 2] := by
  native_decide
-- The stats name the row, and the bits asserted equal to inputs keep their short rows.
example : (statsOf elimProgram {}).eliminations == #[0] &&
    compiledWith bitsInputsProgram (defaultPasses ++ [compact]) #[1, 1, 0] ==
      compiledWith bitsInputsProgram (presetPasses ++ [compact]) #[1, 1, 0] := by native_decide
-- With repeated gates the two tests merge once the share is the sum.
example : [rowsAfter elimRepeatProgram {},
    rowsAfter elimRepeatProgram { uf := { elimination := false } }] == [2, 5] &&
    (statsOf elimRepeatProgram {}).merges == #[(2, 1)] := by native_decide

/-! ### Polynomial forms -/

-- `x * y` and `y * x` are one key as polynomials and two as linear forms.
example : [(statsOf polyKeysProgram polyKeysOnly.uf).merges,
    (statsOf polyKeysProgram linearKeysOnly.uf).merges] == [#[(1, 0)], #[]] := by native_decide
-- The two rows are one polynomial.
example : [rowsAfter polyRowsProgram polyRowsOnly, rowsAfter polyRowsProgram normalRowsOnly,
    rowsAfter polyRowsProgram { uf := { operands := .linear }, dup := some { key := .normal } },
    rowsAfter polyRowsProgram {}] ==
    [1, 2, 2, 1] := by native_decide
-- Once the share is eliminated the two rows are one polynomial.
example : [rowsAfter polyElimProgram {},
    rowsAfter polyElimProgram { dup := some { key := .normal } }] == [1, 2] := by
  native_decide

/-! ### Free rows -/

-- The unused shares go one after the other, and their wires with compaction.
example : countsOf freeProgram freeRowsOnly == (1, 4) &&
    [rowsAfter freeProgram { free := false }, rowsAfter freeProgram {}] == [2, 1] := by
  native_decide
-- An unused isZero and unused bits stay, their wires are in factors or in two rows.
example : rowsAfter keptProgram freeRowsOnly == 5 := by native_decide

/-! ### Range-check overlap -/

-- The wider range check repeats the narrow one in either order, but not past `7`.
example : [rowsAfter overlapProgram overlapOnly, rowsAfter overlapReversed overlapOnly,
    rowsAfter overlapWide overlapOnly,
    rowsAfter overlapProgram { uf := { overlap := false } }, rowsAfter overlapProgram {}] ==
    [2, 2, 9, 3, 1] := by native_decide
example : (statsOf overlapProgram {}).overlaps == #[(1, 0)] := by native_decide
-- With repeated gates the second width-1 check merges and the width-2 check overlaps the first.
example : let stats := statsOf overlapRepeat repeatedOverlap.uf
    rowsAfter overlapRepeat repeatedOverlap == 2 && stats.merges == #[(1, 0)] &&
      stats.overlaps == #[(2, 0)] := by native_decide

/-! ### Range checks past the field -/

/-- Two range checks of `x` at width 3 with different low bits. Holds at x = 0 with the bits of
0 and of 7. -/
def twoWideBits : ClapM 7 Unit := do
  let x ← input 0
  let b ← num2bits 3 x
  let c ← num2bits 3 x
  eq0 (← (← b[0] - c[0]) - (← lit 1))

/-- The bits of 0 at width 3 with the low bit 1. Holds with the bits of 7. -/
def wideConstantBits : ClapM 7 Unit := do
  let b ← num2bits 3 (← lit 0)
  eq0 (← b[0] - (← lit 1))

/-- Range checks of `x` at widths 3 and 4 with different low bits. Holds at x = 0 with the bits
of 7 and of 14. -/
def wideOverlapBits : ClapM 7 Unit := do
  let x ← input 0
  let b ← num2bits 3 x
  let c ← num2bits 4 x
  eq0 (← (← b[0] - c[0]) - (← lit 1))

-- Past `7` small values have a second decomposition, so the bits are neither merged nor computed.
example : [twoWideBits, wideConstantBits, wideOverlapBits].all fun program ↦
    let (source, rows) := loweredOf program
    accepts rows [0, 0, 0] &&
    [defaultPasses ++ [compact], presetPasses ++ [compact]].all fun passes ↦
      accepts (runRows passes source rows).1 [0, 0, 0] := by
  native_decide
-- The bits are forced up to width `log₂ p`, and fpmul needs room for its carries.
example : [UnionFind.forced (p := 7) (.num2bits 2 0), UnionFind.forced (p := 7) (.num2bits 3 0),
    UnionFind.forced (p := 65537) (.fpmul 4 2 #v[0, 0] #v[0, 0] #v[0, 0]),
    UnionFind.forced (p := 65537) (.fpmul 6 2 #v[0, 0] #v[0, 0] #v[0, 0])] ==
    [true, false, true, false] := by native_decide

/-! ### Rows on other wires -/

/-- An isZero of `0 * x`, whose inverse is in no row, and a share of `y`. -/
def zeroIsZero : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let _ ← isZero (← (← lit 0) * x)
  let _ ← share y

-- After compaction moves the wires the gate finders do not run, and every row still holds.
example : [outputOf zeroIsZero #[1, 2, 0] (compact :: defaultPasses),
    outputOf zeroIsZero #[1, 2, 0] ([cfold, compact] ++ defaultPasses)].all Option.isSome &&
    sameInputs zeroIsZero (compact :: defaultPasses) := by
  native_decide

/-- Two tests of a share of 0. -/
def zeroShareTests : ClapM 7 Unit := do
  let s ← share (← lit 0)
  let _ ← isZero s
  let _ ← isZero s

/-- Whether the rows of `program` with `extra` accept the inputs 1, 2, 0, before and after
unionFind. -/
def keepsAccepted (program : ClapM 7 Unit) (extra : Array (NormalQuadratic 7)) : List Bool :=
  let (source, rows) := loweredOf program
  let rows := { rows with rows := rows.rows ++ extra }
  [accepts rows [1, 2, 0], accepts (UnionFind.run {} source rows).1 [1, 2, 0]]

-- A row that reads an inverse is not a row of the circuit, so the gate finders leave the inverse
-- free.
example : [keepsAccepted zeroIsZero #[⟨[(0, 4), (4, 1)], [(0, 1)], []⟩],
    keepsAccepted zeroShareTests #[⟨[(0, 4), (5, 1)], [(0, 1)], []⟩]] ==
    [[true, true], [true, true]] := by native_decide

/-! ### Factors under the replacements -/

/-- `b = x + y` and `a = 3b`, with `a` in a factor. -/
def factorProgram : ClapM 7 Unit := do
  let x ← input 0
  let y ← input 1
  let z ← input 2
  let b ← share (← x + y)
  let a ← share (← (← lit 3) * b)
  eq0 (← (← a * z) - x)

-- Once `a` is `3b`, `b` is in a factor, so `-factors` keeps it and the default eliminates it.
example : [(statsOf factorProgram { factors := false }).eliminations,
      (statsOf factorProgram {}).eliminations] == [#[], #[0]] &&
    [countsOf factorProgram { uf := { factors := false } }, countsOf factorProgram {}] ==
      [(2, 5), (1, 4)] &&
    sameInputs factorProgram (Setup.passes { uf := { factors := false } }) := by native_decide

/-! ### The methods keep the inputs accepted -/

example : [elimProgram, polyKeysProgram, polyRowsProgram, freeProgram, keptProgram, overlapProgram,
    overlapReversed, bitsInputsProgram, polyElimProgram].all fun program ↦
      sameInputs program (defaultPasses ++ [compact]) := by native_decide
example : [elimProgram, polyKeysProgram, polyRowsProgram, freeProgram, overlapProgram,
    overlapReversed, bitsInputsProgram, polyElimProgram].all (liftsBack · {}) := by native_decide
example : [freeProgram, keptProgram].all (liftsBack · freeRowsOnly) := by native_decide

-- Output rows hold on the generated witness, and a failure is shown as without passes.
example : [outputOf elimProgram #[1, 2, 3] (defaultPasses ++ [compact]),
    outputOf freeProgram #[2, 2, 5] (defaultPasses ++ [compact]),
    outputOf overlapProgram #[1, 0, 0] (defaultPasses ++ [compact])].all Option.isSome := by
  native_decide
example : [(polyRowsProgram, (#[1, 2, 3] : Array (ZMod 7))), (freeProgram, #[1, 2, 0]),
    (overlapProgram, #[2, 0, 0]), (bitsInputsProgram, #[1, 0, 0]),
    (polyElimProgram, #[1, 1, 1])].all fun (program, inputs) ↦
      why (witnessError program inputs #[] (defaultPasses ++ [compact])) ==
        why (witnessError program inputs #[] []) := by
  native_decide

/-! ### Settings -/

example : (UnionFind.Config.ofSettings ["union-find", "cap=8", "operands=refs"]).toOption
    == some { UnionFind.Config.unionFind with eliminationTerms := 8, operands := .refs } := by
  native_decide
example : (UnionFind.Config.ofSettings ["-elimination", "pivot=largest", "-factors",
    "polyterms=16", "maxterms=8", "rounds=2", "-repeated", "-constants", "-overlap",
    "-equalities", "+elimination"]).toOption ==
    some ({
      pivot := .largest, factors := false, polyTerms := 16, maxTerms := 8,
      rounds := 2, repeated := false, constants := false, overlap := false,
      rowEqualities := false } : UnionFind.Config) := by native_decide
example : [(UnionFind.Config.ofSettings ["cap=x"]).toOption.isNone,
    (UnionFind.Config.ofSettings ["+nothing"]).toOption.isNone,
    (UnionFind.Config.ofSettings ["+free"]).toOption.isNone,
    (UnionFind.Config.ofSettings ["operands=all"]).toOption.isNone] ==
    [true, true, true, true] := by
  native_decide
example : [(Duplicates.Config.ofSettings ["rowkey=normal", "polyterms=16"]).toOption,
    (Duplicates.Config.ofSettings ["rowkey=all"]).toOption,
    (Duplicates.Config.ofSettings ["-free"]).toOption] ==
    [some ({ key := .normal, polyTerms := 16 } : Duplicates.Config), none, none] := by
  native_decide

/-! ## Selecting passes -/

example : ((byNames (p := 7) ["cfold"]).toOption.map (·.map (·.name))) == some ["cfold"] := by
  native_decide
example : ((byNames (p := 7) ["freeRows", "compact", "duplicates", "unionFind",
    "cfold"]).toOption.map (·.map (·.name))) ==
    some ["cfold", "unionFind", "duplicates", "freeRows", "compact"] := by native_decide
example : (byNames (p := 7) []).toOption.map (·.length) == some 0 := by native_decide
example : (byNames (p := 7) ["unshare"]).toOption.isNone := by native_decide
example : ((byNames (p := 7) ["compact", "unionFind:-elimination,cap=8",
    "duplicates:rowkey=normal"]).toOption.map (·.map (·.name))) ==
    some ["unionFind", "duplicates", "compact"] := by native_decide
example : [(byNames (p := 7) ["unionFind:nothing"]).toOption.isNone,
    (byNames (p := 7) ["cfold:+free"]).toOption.isNone] == [true, true] := by native_decide
-- A pass named twice, a second colon, an empty name and an empty setting are errors.
example : [["unionFind:-overlap", "unionFind:cap=4"], ["cfold", "cfold"],
    ["unionFind:-overlap:cap=4"], [""], [":free"], ["unionFind:"], ["unionFind:-overlap,"],
    ["duplicates:"], ["freeRows:x"]].map (fun names ↦
      match byNames (p := 7) names with
      | .ok _ => "ok"
      | .error e => e) == [
    "pass unionFind is named more than once", "pass cfold is named more than once",
    "unionFind takes one list of settings, not unionFind:-overlap:cap=4", "an empty pass name",
    "an empty pass name", "an empty unionFind setting", "an empty unionFind setting",
    "an empty duplicates setting",
    "only unionFind and duplicates take settings, not freeRows"] := by
  native_decide
-- `unionFind:union-find` with `duplicates:rowkey=normal` is the union-find preset.
example : (match byNames (p := 7)
      ["unionFind:union-find", "duplicates:rowkey=normal", "compact"] with
    | .ok passes => outputOf repeatsProgram #[0, 3, 3] passes
    | .error _ => none) == outputOf repeatsProgram #[0, 3, 3] (presetPasses ++ [compact]) := by
  native_decide

end Clap.Test.R1CS.Opt
