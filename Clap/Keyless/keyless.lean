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
import Clap.Keyless.verifyJWTStructure
import Clap.Keyless.computeJSONStructure
import Clap.Keyless.verifyAudField
import Clap.Keyless.verifyQuotedField
import Clap.Keyless.assertFieldName
import Clap.Keyless.verifyUnquotedField
import Clap.Keyless.verifyEvField
import Clap.Keyless.verifyExtraField
import Clap.Keyless.verifyNonce
import Clap.Keyless.verifyTimestamp
import Clap.Keyless.computeIdentityCommitment
import Clap.Keyless.verifyPublicInputsHash

open Clap Lang FString FArray Primes HashToField

/-- The Aptos Keyless circuit. -/
def keyless (input : FKeylessInput bn254) : ClapM bn254 Unit := do
  -- Phase 1: JWT structural verification (concatenation, base64, SHA2, RSA)
  let jwtPayload ← verifyJWTStructure input.jwtRaw input.rsa

  -- Phase 2: Compute JSON structure for field parsing
  let json ← computeJSONStructure jwtPayload

  -- Phase 3: Verify JWT fields
  verifyAudField json input.aud input.audOverride
  verifyQuotedField (by decide) (by decide) (by decide) json input.uid
  verifyQuotedField (by decide) (by decide) (by decide) json input.iss
  assertFieldName input.iss.name "iss" (← FB.ofBool true)
  verifyUnquotedField (by decide) (by decide) (by decide) json input.iat
  assertFieldName input.iat.name "iat" (← FB.ofBool true)
  verifyQuotedField (by decide) (by decide) (by decide) json input.nonce
  assertFieldName input.nonce.name "nonce" (← FB.ofBool true)

  verifyEvField json input.ev input.uid.name
  verifyExtraField json input.extra

  -- Nonce verification
  verifyNonce input.nonce.value input.commit

  -- Timestamp check
  verifyTimestamp input.iat.value input.commit.expDate input.commit.expHorizon

  -- Identity commitment
  let performAudChecks : FB bn254 ← not input.audOverride.skipAudChecks
  let idc ← computeIdentityCommitment
    performAudChecks
    input.commit.pepper
    input.audOverride.privateAudValue
    input.uid.value
    input.uid.name

  -- Public inputs hash verification
  verifyPublicInputsHash idc input.commit input.rsa input.iss.value
    input.extra input.audOverride input.jwtRaw.b64u_jwt_header_w_dot
    input.publicInputsHash
