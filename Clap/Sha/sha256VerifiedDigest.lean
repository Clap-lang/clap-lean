import Clap.Lang.Core.FB.not
import Clap.Lang.Core.F.ofChar
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Lang.Poseidon.Poseidon
import Clap.Keyless.Input
import Clap.Lang.Data.FString.assertIsConcatenation
import Clap.Lang.Core.FUnit.assert_eq

open Clap Lang FString FArray Primes HashToField

def sorry_sha256VerifiedDigest
  (data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN)
  (paddingStart : F bn254)
  (sha2NumBlocks : F bn254)
  (sha2NumBits : Vector (F bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : Vector (F bn254) SHA2_PADDING_LEN) :
  ClapM bn254 (Vector (F bn254) 4)
:= sorry
