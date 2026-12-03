import Clap.Compiler.Compile
import Clap.Compiler.Ref.UnionFind
import Clap.Test.SoundComplete.FpMul

/-! The witness generator writes each gate's witness where the old fpmul step read a stale cache
entry, and the old and new fpmul steps agree everywhere else. -/

namespace Clap.Test.SoundComplete.Witness

open Clap.SoundComplete Clap.Test.SoundComplete Clap.Test.SoundComplete.FpMul HashConsM
open WitnessGenerator (fpMulUnsafe)

variable {p : ℕ}

private instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

/-! ### A node the old fpmul step read from a stale cache entry -/

/-- `v` is the share's output, made before the share, and `0 - v` comes before the share's
operand. -/
def staleProgram : ClapM 65537 Unit := do
  let a ← liftM (mkVar (p := 65537) 0)
  let b ← liftM (mkVar (p := 65537) 1)
  let v ← liftM (mkVar (p := 65537) 2)
  let c ← liftM (mkConstant (p := 65537) 0)
  discard (c - v)
  discard (share (← a * b))
  discard (fpmul 4 1 #v[a] #v[b] #v[v])

/-- The witness generator of `staleProgram` with the inputs `a` and `b`. -/
def staleWg : WitnessGenerator 65537 :=
  (staleProgram.getCircuit 2 {}).toWg (staleProgram.getHashConsState 2 {}) 2

/-- The inputs 3 and 5, the share's value 15, then the witness of `fpmul 4 1` on 3, 5 and 15. -/
def staleHonest : Array (ZMod 65537) :=
  #[3, 5, 15] ++ fpMulUnsafe #[some 3, some 5, some 15] #[] 4 #v[0] #v[1] #v[2]

-- The step writes the honest trace, and the R1CS accepts it.
example : (staleWg.run? ⟨#[3, 5], rfl⟩).toOption == some staleHonest := by native_decide
example : (compileWithWitness staleProgram #[] #[3, 5]).toOption.isSome = true := by native_decide
-- The old step read `0 - v` as 0, so its isZero inverse and flag and its running flag were wrong.
example : (staleWg.run?Ref ⟨#[3, 5], rfl⟩).toOption.map (firstMismatch · staleHonest) ==
    some (some 31) := by native_decide

/-! ### The old and new fpmul steps agree elsewhere -/

/-- `run?` and `run?Ref` write the same trace for one fpmul gate whose limbs are the inputs `ins`,
and unionFind's old and new steps give the same witness on them as constants. -/
def agrees [Fact p.Prime] (w k : ℕ) (ins : Array (ZMod p)) : Bool :=
  let C := mkCtx p w k
  let wg := Circuit.toWg #[C.g] C.σ (3 * k)
  let values := (List.range ins.size).map fun i ↦ (i, ins[i]!)
  if h : ins.size = wg.numInputs then
    (wg.run? ⟨ins, h⟩).toOption.isSome &&
      (wg.run? ⟨ins, h⟩).toOption == (wg.run?Ref ⟨ins, h⟩).toOption &&
      Opt.UnionFind.evalGateRef C.σ C.g values == some (Opt.UnionFind.evalGate C.g values)
  else false

/-- The limbs of `A`, `B` and `P`, each in `k` limbs of `w` bits. -/
def limbs [Fact p.Prime] (w k A B P : ℕ) : Array (ZMod p) :=
  (natToLimbsV p w k A).toArray ++ (natToLimbsV p w k B).toArray ++ (natToLimbsV p w k P).toArray

example : agrees 2 2 (limbs (p := 65537) 2 2 13 13 11) = true := by native_decide
example : agrees 3 3 (limbs (p := 65537) 3 3 300 200 401) = true := by native_decide
example : agrees 4 2 (limbs (p := 65537) 4 2 143 211 250) = true := by native_decide
example : agrees 8 4 (limbs (p := 65537) 8 4 3000000000 4000000000 4294967291) = true := by
  native_decide
-- The quotient does not fit, the modulus is 0, or a limb is out of range.
example : agrees 4 1 (limbs (p := 65537) 4 1 15 15 1) = true := by native_decide
example : agrees 4 2 (limbs (p := 65537) 4 2 100 200 0) = true := by native_decide
example : agrees (p := 65537) 4 2 #[16, 3, 5, 17, 20, 1] = true := by native_decide
-- No limbs, and limbs of no bits.
example : agrees (p := 65537) 4 0 #[] = true := by native_decide
example : agrees (p := 65537) 0 2 #[0, 0, 0, 0, 0, 0] = true := by native_decide

end Clap.Test.SoundComplete.Witness
