import Clap.Model.Circuit
import Clap.Model.WitnessGenerator.asm
import Clap.Model.WitnessGenerator.eq0
import Clap.Model.WitnessGenerator.fpMul
import Clap.Model.WitnessGenerator.isZero
import Clap.Model.WitnessGenerator.num2bits
import Clap.Model.WitnessGenerator.share
import Clap.Model.ConstraintSystem.toCs

namespace Clap

structure WitnessGenerator (p : ℕ) where
  numInputs : ℕ
  circuit : Circuit
  σ : HashConsSt p

namespace WitnessGenerator

variable {p : ℕ}

def trace_capacity : Gate → ℕ
  | .eq0 _ => eq0.trace_capacity
  | .share _ => share.trace_capacity
  | .isZero _ => isZero.trace_capacity
  | .num2bits w _ => num2bits.trace_capacity w
  | .fpmul w k .. => fpMul.trace_capacity k w
  | .asm _ spec _ => asm.trace_capacity spec.toGateSpec

def gateInputs : Gate → List ExprRef
  | .eq0 e | .share e | .isZero e | .num2bits _ e => [e]
  | .fpmul _ _ a b p' => (a ++ b ++ p').toList
  | .asm _ _ inputs => inputs.toList

def run [Fact (Nat.Prime p)]
  (wg : WitnessGenerator p)
  (inputs : Vector (ZMod p) wg.numInputs) : Array (ZMod p) :=
  let capacity := (wg.circuit.map trace_capacity).sum
  let initTrace := inputs.toArray.append (Array.emptyWithCapacity capacity)
  let initCache : ValueCache p := #[]

  let step (state : ValueCache p × Array (ZMod p)) (gate : Gate) : HashConsM p (ValueCache p × Array (ZMod p)) := do
    let (cache, trace) := state
    let σ ← get
    let varStore : VarStore p := .ofArray (trace.zipIdx.map Prod.swap)
    let extend (cache : ValueCache p) (e : ExprRef) := Expr.evalWithCache varStore cache ⦃e, σ⦄
    let cache := (gateInputs gate).foldl extend cache
    match gate with
    | Gate.eq0 expr => return (cache, eq0 cache trace expr)
    | Gate.share expr => return (cache, share cache trace expr)
    | Gate.isZero expr => return (cache, isZeroUnsafe cache trace expr)
    | Gate.num2bits width expr => return (cache, num2bitsUnsafe cache trace width expr)
    | Gate.fpmul w _ a b p' => fpMulUnsafe cache trace w a b p'
    | Gate.asm _ spec inputs => return (cache, asmUnsafeSilly spec cache trace inputs)

  let (_, trace) := (wg.circuit.foldlM step (initCache, initTrace)).getResult wg.σ
  trace

end WitnessGenerator

def Circuit.toWg {p : ℕ} (circuit : Circuit) (σ : HashConsSt p) (numInputs : ℕ)
:
  WitnessGenerator p
where
  numInputs := numInputs
  circuit := circuit.filter (λ x => match x with | .eq0 _ => false | _ => true)
  σ := ConstraintSystem.offsetHashConsState numInputs σ circuit

end Clap
