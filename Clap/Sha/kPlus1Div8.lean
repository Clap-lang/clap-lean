-- NOT NEEDED: SHA2 is going to be sourced from elsewhere, so this gadget should not be ported
-- here. Left in place for now, pending removal.

import Clap.Lang.Core.FUnit.assert_eq
import Clap.Lang.Core.FB.not
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Lang.Core.FB.assertBool
import Clap.Keyless.assertFieldName
import Clap.Keyless.muxFString
import Clap.Lang.Data.JWT.enforceNotNested
import Clap.Lang.Data.FArray.bits2num
import Clap.Lang.Data.JWT.parseJWTFieldWithQuotedValue
import Clap.Lang.Core.FB.conditionallyAssert
import Clap.Lang.Data.Packing.bytes2BigEndianBits
import Clap.Lang.Data.Packing.bigEndianBits2Num
import Clap.RandomOracle.HashFn
import Clap.Keyless.verifyQuotedField
import Clap.Lang.Data.FString.isSubstring
import Clap.Lang.Core.F.mkF

open Clap Lang FString FArray Primes HashToField

/-- Validate K (number of zero bits in SHA2 padding) and return (K+1)/8.

    `K` is computed by the caller as `num_blocks*512 - padding_start*8 - 1 - 64`.
    This function enforces two constraints and returns the derived byte count:

    1. **Range check:** K < 512 (fits in 9 bits, per RFC 4634). This ensures
       the padding fits within one block boundary. Matches CIRCOM: `_ <== Num2Bits(9)(K);`

    2. **Byte-alignment check:** K mod 8 = 7. This is an invariant that always
       holds for byte-aligned messages: `K ≡ 447 - 8B (mod 512) ⇒ K mod 8 = 7`.
       CIRCOM does not assert this explicitly, it writes `(1+K)/8` as field
       division, which silently fails in downstream substring checks when the
       invariant is violated.

    Returns `(K+1)/8` = the number of "padding without length" bytes (the 0x80
    byte plus K/8 zero bytes). Computed as `K/8 + 1` from the upper 6 bits of
    the 9-bit decomposition of K — no field division needed.

    CIRCOM use sites:
      `AssertIsSubstring(..., padding_without_len, (1+K)/8, padding_start)`
      `AssertIsSubstring(..., L_byte_encoded, 8, padding_start + (K+1)/8)`
-/
def kPlus1Div8 (K : F bn254) : ClapM bn254 (F bn254) := do
  -- Range check (K < 512) + reuse the bit decomposition below.
  let Kbits ← Lang.num2bits 9 K
  -- Assert K mod 8 = 7 (low 3 bits = [1, 1, 1], value 7).
  assert_eq (← FArray.bits2num (Kbits.take 3)) (← mkF 7)
  -- K / 8 = upper 6 bits interpreted as a field element.
  -- (K + 1) / 8 = K/8 + 1  (valid because K + 1 is divisible by 8).
  pure (← (← FArray.bits2num (Kbits.drop 3)) + (← mkF 1))

namespace kPlus1Div8

/-- `BitVec.ofBoolListLE` of the low `k` elements recovers the value mod `2 ^ k` — the
    counterpart to `Clap.ofBoolListLE_drop_toNat`, which only covers the high bits. -/
private lemma ofBoolListLE_take_toNat (l : List Bool) (k : ℕ) :
    (BitVec.ofBoolListLE (l.take k)).toNat = (BitVec.ofBoolListLE l).toNat % 2 ^ k
:= by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat,
    BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases h : i < k <;> simp [h]

/-- The tail of `kPlus1Div8` after the `num2bits` decomposition, proved generically in the
    resulting bit vector so the caller's stale hypotheses don't leak into the `step` chain. -/
private lemma stepTail
  {state : ClapMState bn254} {Kbits : FArray bn254 9} {Kbits_val : Vector Bool 9}
  (h_Kbits : Converts FArray.conversion state Kbits Kbits_val)
  :
  ConvertsM F.conversion
    (do
       assert_eq (← FArray.bits2num (Kbits.take 3)) (← mkF 7)
       pure (← (← FArray.bits2num (Kbits.drop 3)) + (← mkF 1)))
    state
    (FArray.toNum (p := bn254) (Kbits_val.drop 3) + 1)
    (FArray.toNum (p := bn254) (Kbits_val.take 3) = 7)
:= by
  -- Derive both halves before clearing `h_Kbits`, so `step`'s automatic hypothesis-reframing
  -- (which clears every `Converts` hypothesis it finds, including whichever one justified the
  -- current step) has nothing stale left to choke on; `h_take`/`h_drop` get carried forward
  -- under the same names as the proof steps through the chain.
  have h_take := FArray.converts_take (n := 3) h_Kbits
  have h_drop := FArray.converts_drop (n := 3) h_Kbits
  clear h_Kbits
  step FArray.bits2num.convertsM h_take as low3
  step mkF.convertsM as seven
  step assert_eq.convertsM h_low3 h_seven as assert_eq
  step FArray.bits2num.convertsM h_drop as hi6
  step mkF.convertsM as one
  -- The tail `(← hi6) + (← mkF 1)` is in `pure`'s return-tail position, so `do` elides the
  -- trailing bind and `step` never sees a `Bind.bind`/`Functor.map` head here; close directly.
  apply convertsM_of_convertsM (mkAdd.convertsM h_hi6 h_one)
  · rfl
  · simp
  exact fun h => h trivial trivial

lemma convertsM {state : ClapMState bn254}
  {K : F bn254}
  -- Ideal values
  {K_val : ZMod bn254}
  -- Conversion hypotheses
  (h_k : Converts F.conversion state K K_val)
  :
  ConvertsM F.conversion (kPlus1Div8 K) state
    ((((K_val.val % 2 ^ 9) / 8 : ℕ) : ZMod bn254) + 1)
    (K_val.val < 2^9 ∧ K_val.val % 8 = 7)
:= by
  unfold kPlus1Div8
  have h_num2bits := Lang.num2bits.convertsM (w := 9) h_k
  have h_num2bits_converts := Lang.num2bits.converts (w := 9) h_k
  -- The `num2bits` gate always truncates, regardless of whether the range check it also
  -- asserts actually holds — so the value slot above must state the truncated computation
  -- (`K_val.val % 2 ^ 9`), not the "nice" in-range form `(K_val.val + 1) / 8` (as a `ZMod`
  -- division): `Converts`'s `value_eq` is unconditional and the two formulas disagree whenever
  -- `K_val.val % 8 ≠ 7`, e.g. `K_val.val = 1`.
  have h_toNum_full :
      (BitVec.ofBoolListLE
        ((num2bitsLsbPureV 9 K_val |>.map fun x => x == 1).toList)).toNat
      = K_val.val % 2 ^ 9 :=
    ofBoolListLE_num2bitsLsbPureV_toNat 9 K_val
  apply convertsM_of_convertsM (convertsM_bind_and h_num2bits (stepTail h_num2bits_converts))
  · -- value equality: the upper 6 bits, reconstructed, are `(K_val.val % 2^9) / 8`.
    rw [FArray.toNum_eq_ofBoolListLE, Vector.toList_drop, Vector.toList_map,
      ofBoolListLE_drop_toNat, ← Vector.toList_map, h_toNum_full]
    norm_num
  · -- constraints iff: under the range check, the low 3 bits reconstruct `K_val.val % 8`.
    apply and_congr_right
    intro h_range
    have h_take_eq :
        FArray.toNum (p := bn254) ((num2bitsLsbPureV 9 K_val |>.map fun x => x == 1).take 3)
        = ((K_val.val % 8 : ℕ) : ZMod bn254) := by
      rw [FArray.toNum_eq_ofBoolListLE, Vector.toList_take, Vector.toList_map,
        ofBoolListLE_take_toNat, ← Vector.toList_map, h_toNum_full, Nat.mod_mod_of_dvd _ (by decide)]
      norm_num
    rw [h_take_eq]
    have h_lt8 : K_val.val % 8 < bn254 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by unfold Primes.bn254; norm_num)
    constructor
    · intro h
      have h_cast : (↑(K_val.val % 8) : ZMod bn254) = ((7 : ℕ) : ZMod bn254) := by exact_mod_cast h
      have := congrArg ZMod.val h_cast
      rwa [ZMod.val_cast_of_lt h_lt8,
        ZMod.val_cast_of_lt (show (7:ℕ) < bn254 by unfold Primes.bn254; norm_num)] at this
    · intro h
      rw [h]
      norm_num

end kPlus1Div8
