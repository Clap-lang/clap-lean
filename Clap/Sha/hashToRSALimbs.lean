import Clap.Lang.Core.FUnit.assert_eq
import Clap.Lang.Core.FB.not
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Lang.Core.FB.assertBool
import Clap.Keyless.assertFieldName
import Clap.Keyless.muxFString
import Clap.Lang.Data.JWT.enforceNotNested
import Clap.Lang.Data.FArray.bits2num
import Clap.Lang.Data.Widths
import Clap.Lang.Data.JWT.parseJWTFieldWithQuotedValue
import Clap.Lang.Core.FB.conditionallyAssert
import Clap.Lang.Data.Packing.bytes2BigEndianBits
import Clap.Lang.Data.Packing.bigEndianBits2Num
import Clap.RandomOracle.HashFn
import Clap.Keyless.verifyQuotedField
import Clap.Lang.Data.FString.isSubstring
import Clap.Lang.Core.F.mkF

open Clap Lang FString FArray Primes HashToField

/-- Convert 8 × F32 SHA2-256 hash words to 4 × 64-bit limbs for RSA verification.

    SHA2-256 outputs 8 × 32-bit words (most significant first):
      H = word[0] ‖ word[1] ‖ ... ‖ word[7]   (256 bits, word[0] most significant)

    RSA expects 4 × 64-bit limbs in little-endian limb order (limb 0 = least
    significant 64 bits), where each 64-bit limb is formed by pairing two
    adjacent 32-bit words:
      limb[0] = word[6] * 2^32 + word[7]   (least significant 64 bits of hash)
      limb[1] = word[4] * 2^32 + word[5]
      limb[2] = word[2] * 2^32 + word[3]
      limb[3] = word[0] * 2^32 + word[1]   (most significant 64 bits of hash)

    Each F32 is stored LSB-first, but `FBitVec.toF` (= `bits2num`) interprets
    LSB-first bits and produces the correct scalar value of the 32-bit integer.
    So `FBitVec.toF word[i]` already gives us the integer value of that word —
    no bit-level reversal is needed.

    Once we have the 8 words as scalars, combining them into 64-bit limbs is
    pure field arithmetic: `limb = wHi * 2^32 + wLo`.

    Equivalence to the CIRCOM pipeline:

    CIRCOM (keyless.circom):
      signal message_limbs[4] <== BigEndianBitsToScalars(256, 64)(message_bits);
      for (var i = 0; i < 4; i++) { message_limbs_le[i] = message_limbs[3 - i]; }
-/
def hashToRSALimbs (hash : Vector (F32 bn254) 8) : ClapM bn254 (Vector (F bn254) 4) := do
  -- Convert each F32 (LSB-first bits) directly to its scalar value.
  let w ← hash.mapM FArray.bits2num
  -- Combine adjacent 32-bit words into 64-bit limbs via field arithmetic.
  -- SHA output: word[0] is the MSB 32 bits of the hash, word[7] is the LSB 32 bits.
  -- RSA: limb[0] must be the LSB 64 bits of the hash, limb[3] the MSB 64 bits.
  let twoPow32 ← mkF (2^32)
  let limb0 ← (← w[6] * twoPow32) + w[7]  -- bytes 24-31 of hash (least significant)
  let limb1 ← (← w[4] * twoPow32) + w[5]  -- bytes 16-23
  let limb2 ← (← w[2] * twoPow32) + w[3]  -- bytes  8-15
  let limb3 ← (← w[0] * twoPow32) + w[1]  -- bytes  0- 7 (most significant)
  return #v[limb0, limb1, limb2, limb3]

namespace hashToRSALimbs

lemma convertsM {state : ClapMState bn254}
  {hash : Vector (F32 bn254) 8}
  -- Ideal values
  {hash_val : Vector (Vector Bool 32) 8}
  -- Conversion hypotheses
  (h_hash : ∀ i : Fin 8, Converts FArray.conversion state hash[i] hash_val[i])
  :
  let w := hash_val.map toNum
  let limb0 := w[6] * (2^32 : ZMod bn254) + w[7]
  let limb1 := w[4] * (2^32 : ZMod bn254) + w[5]
  let limb2 := w[2] * (2^32 : ZMod bn254) + w[3]
  let limb3 := w[0] * (2^32 : ZMod bn254) + w[1]
  ConvertsM FVec.conversion (hashToRSALimbs hash) state
    (#v[limb0, limb1, limb2, limb3])
    True
:= by
  unfold hashToRSALimbs
  dsimp only
  step (convertsM_mapM (C_elem := FArray.conversion) (f := FArray.bits2num) (f_spec := toNum)
         h_hash (fun h => FArray.bits2num.convertsM h)) as wmap

  have h_w0 := FVec.converts_getElem h_wmap (by omega : (0:ℕ) < 8)
  have h_w1 := FVec.converts_getElem h_wmap (by omega : (1:ℕ) < 8)
  have h_w2 := FVec.converts_getElem h_wmap (by omega : (2:ℕ) < 8)
  have h_w3 := FVec.converts_getElem h_wmap (by omega : (3:ℕ) < 8)
  have h_w4 := FVec.converts_getElem h_wmap (by omega : (4:ℕ) < 8)
  have h_w5 := FVec.converts_getElem h_wmap (by omega : (5:ℕ) < 8)
  have h_w6 := FVec.converts_getElem h_wmap (by omega : (6:ℕ) < 8)
  have h_w7 := FVec.converts_getElem h_wmap (by omega : (7:ℕ) < 8)
  clear h_wmap

  step mkF.convertsM as twoPow32

  step mkMul.convertsM h_w6 h_twoPow32 as prod0
  step mkAdd.convertsM h_prod0 h_w7 as limb0

  step mkMul.convertsM h_w4 h_twoPow32 as prod1
  step mkAdd.convertsM h_prod1 h_w5 as limb1

  step mkMul.convertsM h_w2 h_twoPow32 as prod2
  step mkAdd.convertsM h_prod2 h_w3 as limb2

  step mkMul.convertsM h_w0 h_twoPow32 as prod3
  step mkAdd.convertsM h_prod3 h_w1 as limb3

  apply convertsM_pure
  · exact FVec.converts_push
      (FVec.converts_push
        (FVec.converts_push
          (FVec.converts_push FVec.converts_empty h_limb0)
          h_limb1)
        h_limb2)
      h_limb3
  · trivial

end hashToRSALimbs
