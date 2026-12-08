import Clap.Compiler.Serialize
import Clap.Model.AllocatedProgram

/-! The meaning of an R1CS and the program `compile` takes for an allocated program. -/

namespace Clap.SoundComplete

open Serialize

variable {p : ℕ}

/-- The value of a linear combination under `w`. -/
def lc (w : ℕ → ZMod p) (ts : Array (UInt32 × ℕ)) : ZMod p :=
  (ts.toList.map fun (i, c) ↦ (c : ZMod p) * w i.toNat).sum

/-- `w` gives ONE the value 1 and satisfies every constraint of `r`. -/
def _root_.Clap.Serialize.R1CSv1.Sat (r : R1CSv1) (w : ℕ → ZMod p) : Prop :=
  w 0 = 1 ∧ ∀ c ∈ r.constraints, lc w c.termsA * lc w c.termsB = lc w c.termsC

/-- Some satisfying `w` carries `pub` on the public wires `1 … nPubOut + nPubIn`. -/
def _root_.Clap.Serialize.R1CSv1.Accepts (r : R1CSv1) (pub : ℕ → ZMod p) : Prop :=
  ∃ w : ℕ → ZMod p, r.Sat w ∧
    ∀ i < r.header.nPubOut.toNat + r.header.nPubIn.toNat, w (i + 1) = pub i

/-- The closed program that `compile` takes for an allocated program. -/
def _root_.Clap.AllocatedProgram.toClapM (ap : AllocatedProgram p) : ClapM p Unit := do
  ap.program (← liftM ap.allocate)

end Clap.SoundComplete
