import Clap.Model.All
import Clap.Lang.All
import Clap.RandomOracle.HashFn
import Clap.RandomOracle.RandomOracle
import Clap.FiatShamir.Polynomial
import Clap.Keyless.Allocate
import Clap.Keyless.assertFieldName
import Clap.Keyless.computeIdentityCommitment
import Clap.Keyless.computeJSONStructure
import Clap.Keyless.verifyAudField
import Clap.Keyless.verifyJWTStructure
import Clap.Keyless.verifyNonce
import Clap.Keyless.verifyQuotedField
import Clap.Keyless.verifyUnquotedField
import Clap.Keyless.verifyTimestamp
import Clap.Keyless.verifyEvField
import Clap.Keyless.verifyExtraField
import Clap.Keyless.verifyPublicInputsHash
-- import Clap.Sha.ch
-- import Clap.Sha.kPlus1Div8
-- import Clap.Sha.maj
import Clap.Sha.hashToRSALimbs
import Clap.Sha.sha256VerifiedDigest
import Clap.Examples.PoseidonProgram
import Clap.Examples.RangeCheckedLessThan
import Clap.Test.Backend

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
| `Clap/Test/` | executable checks of the back end |
| `old/` | the previous `Option`/`ZMod` model, kept as reference and never built |
-/
