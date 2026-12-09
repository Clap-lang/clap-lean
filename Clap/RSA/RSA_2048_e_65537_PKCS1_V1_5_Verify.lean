import Clap.Lang.Data.Base64Len.base64UrlDecode
import Clap.Lang.Core.FB.not
import Clap.Lang.Core.F.ofChar
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Sha.sha256VerifiedDigest
import Clap.Lang.Poseidon.Poseidon
import Clap.Keyless.Input
import Clap.Lang.Data.FString.assertIsConcatenation
import Clap.Lang.Core.FUnit.assert_eq

open Clap Lang FString FArray Primes HashToField

variable {p : ℕ}

def sorry_RSA_2048_e_65537_PKCS1_V1_5_Verify
  (sha2_hash : Vector (F p) 4)
  (signature : Vector (F p) 32)
  (pubkey_modulus : Vector (F p) 32)
  : ClapM p Unit
:= sorry
