import Mathlib.FieldTheory.Finite.Basic -- field operations
import Mathlib.Tactic.NormNum.Prime
import CompPoly.Fields.BN254
import CompPoly.Fields.BabyBear.Basic
import CompPoly.Fields.Goldilocks

namespace Primes

/-- Computes the maximum power of 2 that can fit into the input. -/
def maxPow2 (x : ℕ) : ℕ :=
  2^(Nat.log2 x)

def fits (x exp:ℕ) : Bool :=
  maxPow2 x ≥ 2^exp

-- only for small tests and examples
instance : Fact (Nat.Prime 7) := by decide

-- one more than max u16
abbrev fermat_f4 := 65537
instance : Fact (Nat.Prime fermat_f4) := ⟨by norm_num⟩

-- less than 32 bits
abbrev babybear := 15 * 2^27 + 1
instance : Fact (Nat.Prime babybear) := ⟨BabyBear.is_prime⟩
-- TODO norm_num seems to not be working in recent versions
instance : Fact (fits babybear 8) := by decide
instance : Fact (fits babybear 16) := by decide

-- less than 64 bits
abbrev goldilocks := (2^64) - (2^32) + 1

instance : Fact (Nat.Prime goldilocks) := ⟨Goldilocks.is_prime⟩
instance : Fact (fits goldilocks 8) := by decide
instance : Fact (fits goldilocks 16) := by decide
instance : Fact (fits goldilocks 32) := by decide

-- less than 256 bits
-- BN254 scalar field
def bn254 := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : Fact (Nat.Prime bn254) := ⟨BN254.ScalarField_is_prime⟩
instance : Fact (fits bn254 8) := by decide
instance : Fact (fits bn254 16) := by decide
instance : Fact (fits bn254 32) := by decide
instance : Fact (fits bn254 64) := by decide

/-- `bn254 ≠ 0`. -/
instance instNeZeroBn254 : NeZero bn254 := ⟨by decide⟩

/-- `bn254 ≥ 2`, for the boolean gadgets built over it. -/
instance instAtLeastTwoBn254 : Nat.AtLeastTwo bn254 := ⟨by decide⟩

end Primes
