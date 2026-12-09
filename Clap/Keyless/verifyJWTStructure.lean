import Clap.Lang.Data.Base64Len.base64UrlDecode
import Clap.Lang.Core.FB.not
import Clap.Lang.Core.F.ofChar
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Sha.sha256VerifiedDigest
import Clap.Lang.Poseidon.Poseidon
import Clap.Keyless.Input
import Clap.RSA.RSA_2048_e_65537_PKCS1_V1_5_Verify
import Clap.Lang.Data.FString.assertIsConcatenation
import Clap.Lang.Core.FUnit.assert_eq

open Clap Lang FString FArray Primes HashToField

/-- Verify JWT structural integrity.
    Concatenation, SHA2 padding, SHA2 hash, RSA signature, and base64 decode.
    Returns the decoded JWT payload as an FString. -/
def verifyJWTStructure (jwtRaw : JWTRawInput bn254) (rsa : RSAInput bn254) :
  ClapM bn254 (FString bn254 MAX_JWT_PAYLOAD_LEN)
:= do
  -- Step 1: Assert header_w_dot ++ payload_sha2_padded = jwt_no_sig_sha2_padded
  FString.assertIsConcatenation (by decide) (by decide)
    jwtRaw.b64u_jwt_no_sig_sha2_padded.data
    jwtRaw.b64u_jwt_header_w_dot
    jwtRaw.b64u_jwt_payload_sha2_padded
  -- Assert the last character of header_w_dot is '.' (ASCII 46)
  -- This prevents the circuit from being tricked about where the payload starts.
  let dot ←
    selectArrayValue _
      jwtRaw.b64u_jwt_no_sig_sha2_padded.data
      (jwtRaw.b64u_jwt_header_w_dot.len - 1)
  assert_eq dot (← ofChar '.')
  -- Steps 2–3: SHA2-256 padding verification + hash computation
  -- Unified into a single call that verifies RFC 4634 padding and computes
  -- the SHA2-256 hash, returning 4 × 64-bit limbs for RSA.
  -- CIRCOM: SHA2_256_PaddingVerify(...) + SHA2_256_Prepadded_Hash(...)
  -- paddingStart = where real data ends = header_w_dot_len + payload_sha2_padded_len
  -- CIRCOM: b64u_jwt_header_w_dot_len + b64u_jwt_payload_sha2_padded_len
  let paddingStart ←
    jwtRaw.b64u_jwt_header_w_dot.len + jwtRaw.b64u_jwt_payload_sha2_padded.len
  let sha2Hash ←
    sorry_sha256VerifiedDigest
      jwtRaw.b64u_jwt_no_sig_sha2_padded
      paddingStart
      jwtRaw.sha2_num_blocks
      jwtRaw.sha2_num_bits
      jwtRaw.sha2_padding
  -- Step 4: RSA signature verification (STUB)
  sorry_RSA_2048_e_65537_PKCS1_V1_5_Verify sha2Hash rsa.signature rsa.pubkeyModulus
  -- Step 4b: Assert b64u_jwt_payload is a valid prefix of b64u_jwt_payload_sha2_padded
  -- This removes SHA2 padding and ensures consistency.
  -- CIRCOM: AssertIsSubstring(b64u_jwt_payload_sha2_padded, ..., b64u_jwt_payload, ..., 0)
  let paddedHash ← hashBytesToField jwtRaw.b64u_jwt_payload_sha2_padded
  assertIsSubstring (by decide) jwtRaw.b64u_jwt_payload_sha2_padded.data paddedHash
    jwtRaw.b64u_jwt_payload 0
  -- Step 5: Base64-decode the payload
  Base64.base64UrlDecode (by decide) jwtRaw.b64u_jwt_payload

namespace verifyJWTStructure

end verifyJWTStructure
