import Clap.Model.AllocatedProgram
import Clap.Model.Convert.Specialised
import Clap.Model.ConstraintSystem.toCs
import Clap.Model.PublicInput
import Clap.Model.WitnessGenerator.toWg
import Clap.Util.Containers
import Clap.Lang.Poseidon.Poseidon
import Clap.Lang.Core.FUnit.assert_eq
/-!
# A worked `AllocatedProgram`

An end-to-end example: a program that takes `k` field elements plus a claimed hash, computes
Poseidon over the `k` inputs and asserts the result equals the claim. It allocates those
`k + 1` values as public inputs and specifies the program with `PoseidonCircuitSpec`. That the
constraint system holds exactly when the claim is the Poseidon hash of the inputs is `odysseus`,
in [Clap/SoundComplete/Examples/](../SoundComplete/Examples/Poseidon.lean).

This is a demonstration of the public-input layer, not a library. It carries the repo's one
deliberate `sorry`: `poseidon.convertsM` stands in for a `ConvertsM` lemma about
`poseidonBN254`, which has not been proved — the spec it is stated against is the `opaque`
`poseidonSpec` below, so it is unprovable by construction. Everything downstream of it is a
real proof.

See [docs/public-inputs.md](../../docs/public-inputs.md).
-/

namespace Clap

open Lang Lang.Poseidon


/--
Here we say that we have a poseidon program that allocates 2 inputs, first of which compound.
Note that given how the infrastructure works, the `program` here will start 'working'
only after `mkInputVectorF` and `mkInputF` are run, producing an appropriate `ClapMState`.
-/
def poseidonProgram (k : ℕ) : AllocatedProgram Primes.bn254 where
  InputT := Vector (F Primes.bn254) k × F Primes.bn254
  program := fun (input, hash) ↦ do
    let result ← poseidonBN254 input
    assert_eq result hash
  numAlloc := k + 1
  allocate := do
    let (vec, numAlloc) ← mkInputVectorF 0 k
    let (f, _numAlloc) ← mkInputF numAlloc
    return (vec, f)

section Spec

/-
Suppose `poseidonSpec` is a lean function implementing poseidon.
Yes, we have this in our crypto repo, but ::effort::.
-/

opaque poseidonSpec {k} (inputs : Vector (ZMod Primes.bn254) k) : ZMod Primes.bn254

/--
The only sorry in the example.

This says that the circuit `poseidonBN254` conforms to `poseidonSpec`.
Of course, this can't be proven for the `opaque` spec.
-/
theorem poseidon.convertsM
  {k}
  {inputs : Vector (F Primes.bn254) k} {state}
  {input_vals : Vector (ZMod Primes.bn254) k}
  (h : ∀ i : Fin k, Converts F.conversion state inputs[i] input_vals[i])
  :
  ConvertsM F.conversion (poseidonBN254 inputs) state (poseidonSpec input_vals) True := by
  sorry

/--
The spec for the full `program`, i.e. in `ClapM Unit` with the extra `assert_eq`.
-/
theorem PoseidonCircuitSpec
  {k}
  {state}
  {input : Vector (F Primes.bn254) k × F Primes.bn254}
  {input_vals : Vector (ZMod Primes.bn254) k}
  {input_val2 : ZMod Primes.bn254}
  (h₀ : Converts F.conversion state input.2 input_val2)
  (h : ∀ i : Fin k, Converts F.conversion state input.1[i] input_vals[i])
  :
  ConvertsM FUnit.conversion
    ((poseidonProgram k).program input) state ()
    (poseidonSpec input_vals = input_val2) := by
  unfold poseidonProgram
  dsimp
  step poseidon.convertsM h as poseidon
  apply convertsM_of_convertsM (assert_eq.convertsM h_poseidon h₀) rfl
  simp

end Spec

end Clap
