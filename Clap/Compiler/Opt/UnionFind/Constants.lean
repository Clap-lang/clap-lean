import Clap.Compiler.Opt.UnionFind.Basic
import Clap.Model.WitnessGenerator.toWg

/-!
# Gates on constants

 evaluates the gates whose operands are constant.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace UnionFind

/-- The values the witness step of gate `g` gives when its operands hold these constants. -/
def evalGate (σ : HashConsSt p) (gate : Gate) (g : ℕ) (values : List (ExprRef × ZMod p)) : Option (Array (ZMod p)) :=
  let hi := values.foldl (fun m (r, _) ↦ max m (r + 1)) 0
  let cache : ValueCache p := values.foldl (fun c (r, v) ↦ c.set! r (some v)) (.replicate hi none)
  -- The fpmul step reads constants it makes, which can sit below its operands.
  let done := match gate with
    | .fpmul .. => 0
    | _ => hi
  match ((WitnessGenerator.runStep (cache, done, #[]) (gate, g)).run.run σ).1 with
  | .ok (_, _, trace) => some trace
  | .error _ => none

/-- Each gate with slots whose operands are constant has the values its witness step computes. -/
def constants : GateFinder p where
  readsForms := true
  State := Unit
  init := ()
  step source view _ :=
    if gateSlots view.gate == 0 || !forced (p := p) view.gate then (#[], ()) else
    let values := (view.args.zip view.forms).mapM fun (r, f) ↦ (f.bind constantOf?).map (r, ·)
    match values.bind (evalGate source.cs.σ view.gate view.index) with
    | some outputs => (foldIdx outputs #[] fun eqs v i ↦
        eqs.push ⟨insertCoeff 0 (-v) [(view.start + i, 1)], .constant view.index⟩, ())
    | none => (#[], ())

end UnionFind

end Clap.Opt
