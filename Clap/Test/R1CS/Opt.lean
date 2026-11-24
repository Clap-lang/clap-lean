import Clap.Compiler.Compile
import Clap.Test.R1CS.Pipeline

/-!
# Optimization passes

`cfold` on small systems over `ZMod 7`.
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
    traces.all fun values ↦ (cfold.run cs).1.runSpec values == cs.runSpec values := by
  native_decide

-- A trace without slot 5 rejects `0 * v5` before the fold and accepts it after. The theorem needs
-- every variable in the trace.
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

/-! ## `compile` with passes -/

/-- The `compile` message of `program` with three inputs, or "ok". -/
def messageWith (program : ClapM 7 Unit) [HasTrace program] (passes : List (Pass 7)) : String :=
  match compile program 3 0 passes with
  | .error message => message
  | .ok _ => "ok"

-- The messages of programs that cfold does not change.
example : messageWith cubicProgram [cfold] == messageWith cubicProgram [] := by native_decide
example : messageWith plainCubicProgram [cfold] == messageWith plainCubicProgram [] := by
  native_decide
example : messageWith dotProgram [cfold] == messageWith dotProgram [] := by native_decide
example : messageWith sharedProgram [cfold] == "ok" := by native_decide

/-- R1CS rows and witness of `program` on inputs 2, 3, 4, or the message. -/
def compiledWith (program : ClapM 7 Unit) [HasTrace program] (passes : List (Pass 7)) :
    String × Option (Array Serialize.Constraint × Array Nat) :=
  match compileWithWitness program #[2, 3, 4] #[] passes with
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

open Lean Elab Term in
/-- The line this term is written on. -/
local elab "currentLine%" : term => do
  return mkNatLit ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line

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
    let pad := "".pushn ' ' ((toString line).length + 1)
    messageWith foldedSiteProgram [cfold] == lines [needHeader 1,
      "• product with a quadratic factor: e6 := v0 * v1 * 1 * v2",
      s!"{pad}┌─ {file}:{line}:2 in foldedSiteProgram",
      s!"{line} │ let xyz ← xy1 * z",
      s!"{pad}= gate 0 (eq0) emitted at {file}:{line + 1}:2: eq0 xyz",
      s!"{pad}= share e4 := v0 * v1, built at {file}:{line - 2}:2: let xy ← x * y"] := by
  native_decide

/-! ## Selecting passes -/

example : ((byNames (p := 7) ["cfold"]).toOption.map (·.map (·.name))) == some ["cfold"] := by
  native_decide
example : (byNames (p := 7) []).toOption.map (·.length) == some 0 := by native_decide
example : (byNames (p := 7) ["dedup"]).toOption.isNone := by native_decide

end Clap.Test.R1CS.Opt
