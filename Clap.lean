import Clap.Model.All
import Clap.Lang.All
import Clap.RandomOracle.HashFn
import Clap.RandomOracle.RandomOracle
import Clap.FiatShamir.Polynomial
import Clap.Keyless.Allocate
import Clap.Examples.PoseidonProgram
import Clap.Examples.RangeCheckedLessThan
import Clap.Test.Backend
import Clap.Test.GateOutputs
import Clap.Test.R1CS.FpMul
import Clap.Test.R1CS.Remap
import Clap.Test.R1CS.Witness
import Clap.Test.R1CS.Lowering
import Clap.Test.R1CS.Messages
import Clap.Test.R1CS.Pipeline
import Clap.Test.R1CS.Opt
import Clap.SoundComplete.Gates.Eq0
import Clap.SoundComplete.Gates.Share
import Clap.SoundComplete.Gates.IsZero
import Clap.SoundComplete.Gates.Num2bits
import Clap.SoundComplete.Gates.FpMul
import Clap.SoundComplete.Gates.Witness
import Clap.SoundComplete.FpMul.Honest
import Clap.SoundComplete.FpMul.Computes
import Clap.SoundComplete.FpMul.Witness
import Clap.SoundComplete.Compile
import Clap.SoundComplete.Files
import Clap.SoundComplete.Program.Layout
import Clap.SoundComplete.Program.Conversions
import Clap.SoundComplete.Program.Models
import Clap.SoundComplete.Program.Plain
import Clap.SoundComplete.Examples.RangeCheckedLessThan
import Clap.SoundComplete.Examples.Poseidon
import Clap.Test.SoundComplete.Mirror
import Clap.Test.SoundComplete.Gates
import Clap.Test.SoundComplete.FpMul
import Clap.Test.SoundComplete.Witness
import Clap.Test.SoundComplete.R1CS
import Clap.Test.SoundComplete.Compile
import Clap.Test.SoundComplete.Files
import Clap.Test.SoundComplete.Program
import Clap.Compiler.toR1CS
import Clap.Compiler.Compile
import Clap.Compiler.Opt
import Clap.Compiler.Ref.UnionFind

/-!
# CLAP

| Directory | What it holds |
|---|---|
| `Clap/Util/` | model-agnostic maths and Lean/Std lemmas |
| `Clap/Tactic/` | proof automation, chiefly the `step` tactic |
| `Clap/Model/` | the `ClapM` model, expression heap, monad, semantics, refinement, back ends |
| `Clap/RandomOracle/` | hash families (`HashFn`), random-oracle queries, and the random oracle itself: uniformity, Schwartz–Zippel, the fresh-query lemma. Below `Lang/` |
| `Clap/FiatShamir/` | the polynomial algebra behind the Fiat–Shamir checks: zero extension, vectors as polynomials, and root counting. Below `Lang/` |
| `Clap/Lang/` | the gadget library: `Gate/`, then `Core/`, then `Poseidon/`, then `Data/` (hash-to-field and the Fiat–Shamir string checks included) |
| `Clap/Keyless/` | the Aptos Keyless application |
| `Clap/Examples/` | worked end-to-end programs |
| `Clap/SoundComplete/` | soundness and completeness of the compiler against the model |
| `Clap/Test/` | executable checks of the back end |
| `old/` | the previous `Option`/`ZMod` model, kept as reference and never built |
-/
