import Clap.Lang.Core.FB.not
import Clap.Lang.Core.F.ofChar
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Lang.Poseidon.Poseidon
import Clap.Keyless.Input
import Clap.Lang.Data.FString.assertIsConcatenation
import Clap.Lang.Core.FUnit.assert_eq
import Clap.Sha.kPlus1Div8

open Clap Lang FString FArray Primes HashToField

def sha256VerifyPadding
  (data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN)
  (paddingStart : F bn254)
  (sha2NumBlocks : F bn254)
  (sha2NumBits : Vector (F bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : Vector (F bn254) SHA2_PADDING_LEN) :
  ClapM bn254 Unit
:= do
  -- Padding verification (RFC 4634 §4.1)

  -- K = number of zero bits between the leading 1-bit and the 64-bit length field.
  -- CIRCOM (PaddingVerify.circom):
  --   var len_bits = num_blocks * 512;
  --   var padding_start_bits = padding_start * 8;
  --   var K = len_bits - padding_start_bits - 1 - 64;
  let blockBits ← sha2NumBlocks * (← mkF 512)
  let paddingBits ← paddingStart * (← mkF 8)
  let diff1 ← blockBits - paddingBits
  let diff2 ← diff1 - (← mkF 1)
  let K ← diff2 - (← mkF 64)

  -- Validate K and compute (K+1)/8 = number of padding bytes before the length field.
  -- Encapsulates the range check (K < 512) and byte-alignment (K mod 8 = 7).
  -- See `kPlus1Div8` for details.
  let KPlus1Div8 ← kPlus1Div8 K

  -- Compute the Fiat-Shamir hash seed for substring checks.
  -- CIRCOM (PaddingVerify.circom):
  --   signal in_hash <== HashBytesToFieldWithLen(MAX_INPUT_LEN)(in, num_blocks*64);
  -- The length argument is the total padded byte count (= num_blocks * 64 bytes).
  let paddedLen ← sha2NumBlocks * (← mkF 64)
  let dataHash ← hashBytesToField {data with len := paddedLen}

  -- RFC 4634 §4.1.a: The padding bytes (0x80 followed by K/8 zero bytes) appear
  -- at position `paddingStart` in the data.
  -- CIRCOM (PaddingVerify.circom):
  --   AssertIsSubstring(MAX_INPUT_LEN, 64)(in, in_hash, padding_without_len, (1+K)/8, padding_start);
  -- We wrap sha2Padding as an FString for the substring check.
  let paddingFStr : FString bn254 SHA2_PADDING_LEN := ⟨sha2Padding, KPlus1Div8⟩
  assertIsSubstring (by decide) data.data dataHash paddingFStr paddingStart

  -- RFC 4634 §4.1.a: First padding byte must be 0x80 (binary: 10000000).
  -- CIRCOM (PaddingVerify.circom): padding_without_len[0] === 128;
  assert_eq sha2Padding[0]! (← mkF 128)

  -- RFC 4634 §4.1.b: All remaining padding bytes (indices 1..63) must be zero.
  -- CIRCOM (PaddingVerify.circom):
  --   for (var i = 1; i < 64; i++) { padding_without_len[i] === 0; }
  for h : i in [1:64] do assert_eq sha2Padding[i] (← mkF 0)

  -- RFC 4634 §4.1.c: The 8-byte big-endian length encoding appears immediately
  -- after the zero-padded bytes.
  -- CIRCOM (PaddingVerify.circom):
  --   AssertIsSubstring(MAX_INPUT_LEN, 8)(in, in_hash, L_byte_encoded, 8, padding_start+(K+1)/8);
  let eightLen ← mkF 8
  let numBitsFStr : FString bn254 SHA2_NUM_BITS_LEN := ⟨sha2NumBits, eightLen⟩
  let paddingPlusLen ← paddingStart + KPlus1Div8
  assertIsSubstring (by decide) data.data dataHash numBitsFStr paddingPlusLen

  -- RFC 4634 §4.1.c: The decoded length must equal 8 * paddingStart (message length in bits).
  -- CIRCOM (PaddingVerify.circom):
  --   signal L_bits[64] <== Bytes2BigEndianBits(8)(L_byte_encoded);
  --   signal L_decoded <== BigEndianBits2Num(64)(L_bits);
  --   L_decoded === 8*padding_start;
  let lBits ← Packing.bytes2BigEndianBits sha2NumBits
  let lDecoded ← Packing.bigEndianBits2Num lBits
  let eight ← mkF 8
  let rhs ← eight * paddingStart
  assert_eq lDecoded rhs

def sha256VerifiedDigest
  (data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN)
  (paddingStart : F bn254)
  (sha2NumBlocks : F bn254)
  (sha2NumBits : (FVec bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : (FVec bn254) SHA2_PADDING_LEN) :
  ClapM bn254 ((FVec bn254) 4)
:= do
  sha256VerifyPadding data paddingStart sha2NumBlocks sha2NumBits sha2Padding
  sorry

namespace sha256VerifyPadding

def sha256VerifyPaddingSpec
  (data : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN)
  (data_len : ZMod bn254)
  (paddingStart : ZMod bn254)
  (sha2NumBlocks : ZMod bn254)
  (sha2NumBits : Vector (ZMod bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : Vector (ZMod bn254) SHA2_PADDING_LEN) :
  Prop
:= by
  sorry

lemma convertsM {state}
  {data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN}
  {paddingStart : F bn254}
  {sha2NumBlocks : F bn254}
  {sha2NumBits : FVec bn254 SHA2_NUM_BITS_LEN}
  {sha2Padding : FVec bn254 SHA2_PADDING_LEN}
  -- Ideal values
  {data_vals : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN}
  {data_len_val : ZMod bn254}
  {paddingStart_val sha2NumBlocks_val : ZMod bn254}
  {sha2NumBits_val : Vector (ZMod bn254) SHA2_NUM_BITS_LEN}
  {sha2Padding_val : Vector (ZMod bn254) SHA2_PADDING_LEN}
  -- Conversion hypotheses
  (h_data     : Converts FVec.conversion state data.data data_vals)
  (h_data_len : Converts F.conversion state data.len data_len_val)
  (h_ps : Converts F.conversion state paddingStart paddingStart_val)
  (h_sha_blocks : Converts F.conversion state sha2NumBlocks sha2NumBlocks_val)
  (h_sha_bits : Converts FVec.conversion state sha2NumBits sha2NumBits_val)
  (h_sha_padding : Converts FVec.conversion state sha2Padding sha2Padding_val)
  :
  ConvertsM FUnit.conversion
    (sha256VerifyPadding data paddingStart sha2NumBlocks sha2NumBits sha2Padding)
    state
    ()
    (sha256VerifyPaddingSpec data_vals data_len_val paddingStart_val
      sha2NumBlocks_val
      sha2NumBits_val
      sha2Padding_val
    )
:= sorry

end sha256VerifyPadding

namespace sha256VerifiedDigest

def sha256VerifiedDigestSpec
  (data : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN)
  (data_len : ZMod bn254)
  (paddingStart : ZMod bn254)
  (sha2NumBlocks : ZMod bn254)
  (sha2NumBits : Vector (ZMod bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : Vector (ZMod bn254) SHA2_PADDING_LEN) :
  Vector (ZMod bn254) 4
:= by
  sorry

lemma convertsM {state}
  {data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN}
  {paddingStart : F bn254}
  {sha2NumBlocks : F bn254}
  {sha2NumBits : FVec bn254 SHA2_NUM_BITS_LEN}
  {sha2Padding : FVec bn254 SHA2_PADDING_LEN}
  -- Ideal values
  {data_vals : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN}
  {data_len_val : ZMod bn254}
  {paddingStart_val sha2NumBlocks_val : ZMod bn254}
  {sha2NumBits_val : Vector (ZMod bn254) SHA2_NUM_BITS_LEN}
  {sha2Padding_val : Vector (ZMod bn254) SHA2_PADDING_LEN}
  -- Conversion hypotheses
  (h_data     : Converts FVec.conversion state data.data data_vals)
  (h_data_len : Converts F.conversion state data.len data_len_val)
  (h_ps : Converts F.conversion state paddingStart paddingStart_val)
  (h_sha_blocks : Converts F.conversion state sha2NumBlocks sha2NumBlocks_val)
  (h_sha_bits : Converts FVec.conversion state sha2NumBits sha2NumBits_val)
  (h_sha_padding : Converts FVec.conversion state sha2Padding sha2Padding_val)
  :
  ConvertsM FVec.conversion
    (sha256VerifiedDigest data paddingStart sha2NumBlocks sha2NumBits sha2Padding)
    state
    (sha256VerifiedDigestSpec data_vals data_len_val paddingStart_val
      sha2NumBlocks_val
      sha2NumBits_val
      sha2Padding_val
    )
    (sha256VerifyPadding.sha256VerifyPaddingSpec data_vals data_len_val paddingStart_val
      sha2NumBlocks_val
      sha2NumBits_val
      sha2Padding_val
    )
:= sorry

end sha256VerifiedDigest
