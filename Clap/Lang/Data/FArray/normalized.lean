import Clap.Model.Convert.Specialised

namespace Clap.Lang.FArray

variable {p : ℕ}

/-- Clean's `Normalized x ∧ valueBits x = v.toNat`. -/
abbrev NormalizedWithValues {w : ℕ} (state : ClapMState p) (x : FArray p w) (v : BitVec w) : Prop :=
  Converts FArray.conversion state x v.toBits

end Clap.Lang.FArray
