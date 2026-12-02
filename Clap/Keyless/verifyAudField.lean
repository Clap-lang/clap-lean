import Clap.Lang.Core.FB.not
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Lang.Poseidon.Poseidon
import Clap.Lang.Core.FB.assertBool
import Clap.Lang.Core.FB.not
import Clap.Lang.Core.F.conditionalSwap
import Clap.Keyless.Input
import Clap.Keyless.assertFieldName
import Clap.Keyless.muxFString
import Clap.Lang.Data.JWT.enforceNotNested
import Clap.Lang.Data.JWT.parseJWTFieldWithQuotedValue
import Clap.Lang.Core.FB.conditionallyAssert
import Clap.RandomOracle.HashFn

import Clap.Lang.Data.FString.isSubstring

open Clap Lang FString FArray Primes Poseidon RandomOracle

/-- Verify the audience (aud) field with override and skip support.
    CIRCOM: the `ParseJWTFieldWithQuotedValue` takes a `skip_checks` flag;
    in Lean we handle this by conditionally running the verification. -/
def verifyAudField (json : JSONStructure bn254)
  (aud : JWT.QuotedFieldInput bn254 MAX_AUD_KV_PAIR_LEN MAX_AUD_NAME_LEN MAX_AUD_VALUE_LEN)
  (audOverride : AudOverrideInput bn254) :
  ClapM bn254 Unit
:= do
  -- Validate boolean flags
  FB.assertBool audOverride.useAudOverride
  FB.assertBool audOverride.skipAudChecks
  -- Cannot skip aud checks while using override
  eq0 (← audOverride.skipAudChecks * audOverride.useAudOverride)

  /- In order to use `parseJWTFieldWithQuotedValue.convertsM` we need a
  `Converts FB.conversion` fact about its 5th parameter. But `skipAudChecks`
  is of type `F p`. The `FB.assertBool` checks only add constraints, not info we can use
  in the spec. Therefore we "convert" it into a `FB p` like this: -/
  let skipAudChecksB  : FB bn254 ← eq (← mkF 1) audOverride.skipAudChecks
  -- And similarily for calling `muxFString.convertsM`, we need `useAudOverrideB`
  let useAudOverrideB : FB bn254 ← eq (← mkF 1) audOverride.useAudOverride
  let performAudChecks : FB bn254 ← not skipAudChecksB
  -- Mux the effective aud value: if useAudOverride then override else private
  let audValue ← muxFString useAudOverrideB audOverride.overrideAudValue audOverride.privateAudValue
  -- Construct the effective field input with muxed value
  let audEff : JWT.QuotedFieldInput bn254 _ _ _ := { aud with value := audValue }
  -- Assert field is a substring of the decoded JWT payload (conditioned on performAudChecks)
  let field_passes ← FString.isSubstring (by decide) json.payload.data json.payloadHash audEff.field audEff.nameIndex
  FB.conditionallyAssert performAudChecks field_passes
  -- Assert fieldStringBodies matches stringBodies (conditioned on performAudChecks)
  -- CIRCOM: AssertIsSubstring(stringBodies, jwt_payload_hash, aud_field_string_bodies, aud_field_len, aud_index)
  let sb_passes ← FString.isSubstring (by decide) json.stringBodies.data json.payloadHash audEff.fieldStringBodies audEff.nameIndex
  FB.conditionallyAssert performAudChecks sb_passes
  -- Assert field is not inside nested brackets
  enforceNotNested audEff.nameIndex audEff.field.len json.bracketsDepthMap
  -- Parse the field structure, gated by skipAudChecks.
  -- CIRCOM: `succeed = checks_pass OR skip_checks; succeed === 1`
  -- We model this by passing skipChecks to the parser, which gates each constraint
  -- with `perform * constraint === 0` where `perform = NOT(skipChecks)`.
  parseJWTFieldWithQuotedValue audEff (by decide) (by decide) skipAudChecksB
  -- Verify aud name is literally "aud" (conditioned on performAudChecks)
  -- CIRCOM: aud_name[i] * performAudChecks === EXPECTED[i] * performAudChecks
  assertFieldName aud.name "aud" performAudChecks

namespace verifyAudField

lemma convertsM {H : HashFn} (h_H : Computes H) {state : ClapMState bn254}
  -- Circuit parameters
  {json : JSONStructure bn254}
  {aud : JWT.QuotedFieldInput bn254 MAX_AUD_KV_PAIR_LEN MAX_AUD_NAME_LEN MAX_AUD_VALUE_LEN}
  {audOverride : AudOverrideInput bn254}
  -- Ideal values for `aud : JWT.QuotedFieldInput`
  {field_vals : Vector (ZMod bn254) MAX_AUD_KV_PAIR_LEN}
  {sb_vals    : Vector Bool         MAX_AUD_KV_PAIR_LEN}
  {name_val : String}
  {field_len sb_len colon_index_val value_index_val name_index_val : ZMod bn254}
  -- Ideal values for `json : JSONStructure`
  {payload_val : String}
  {payloadHash_val : ZMod bn254}
  {stringBodies_val     : Vector Bool MAX_JWT_PAYLOAD_LEN}
  {bracketsDepthMap_val : Vector (ZMod bn254) MAX_JWT_PAYLOAD_LEN}
  -- Ideal values for `audOverride : AudOverrideInput`
  {useAudOverride_val skipAudChecks_val : ZMod bn254}
  {privateAudValue_val overrideAudValue_val : String}
  -- Conversion hypotheses for `aud : JWT.QuotedFieldInput`
  (h_field_val : Converts FVec.conversion    state aud.field.data field_vals)
  (h_sb_val    : Converts FArray.conversion  state aud.fieldStringBodies.data sb_vals)
  (h_sb_len    : Converts F.conversion       state aud.fieldStringBodies.len sb_len)
  (h_field_len : Converts F.conversion       state aud.field.len field_len)
  (h_name      : Converts FString.conversion state aud.name name_val)
  (h_ci        : Converts F.conversion       state aud.colonIndex colon_index_val)
  (h_vi        : Converts F.conversion       state aud.valueIndex value_index_val)
  (h_ni        : Converts F.conversion       state aud.nameIndex name_index_val)
  -- Conversion hypotheses for `json : JSONStructure`
  (h_payload          : Converts FString.conversion state json.payload payload_val)
  (h_payloadHash      : Converts F.conversion       state json.payloadHash payloadHash_val)
  (h_stringBodies     : Converts FArray.conversion  state json.stringBodies.data stringBodies_val)
  (h_bracketsDepthMap : Converts FVec.conversion    state json.bracketsDepthMap bracketsDepthMap_val)
  -- Conversion hypotheses for `audOverride : AudOverrideInput`
  (h_useAudOverride   : Converts F.conversion       state audOverride.useAudOverride useAudOverride_val)
  (h_skipAudChecks    : Converts F.conversion       state audOverride.skipAudChecks skipAudChecks_val)
  (h_privateAudValue  : Converts FString.conversion state audOverride.privateAudValue privateAudValue_val)
  (h_overrideAudValue : Converts FString.conversion state audOverride.overrideAudValue overrideAudValue_val)
  -- Range bounds (`w := 20` is hard-coded in the body)
  (h_name_len_w : name_val.length < 2 ^ 20)
  (h_colon_index_w : colon_index_val.val < 2 ^ 20)
  (h_value_index_w : value_index_val.val < 2 ^ 20)
  (h_field_len_w : field_len.val < 2 ^ 20)
  :
  let audVal_val := if useAudOverride_val ≠ 0 then overrideAudValue_val else privateAudValue_val
  name_val.length + audVal_val.length < 2 ^ 20 →
  let payloadV := encodeV (p := bn254) MAX_JWT_PAYLOAD_LEN payload_val
  let audValV := encodeV (p := bn254) MAX_AUD_VALUE_LEN audVal_val
  let audNameV := encodeV (p := bn254) MAX_AUD_NAME_LEN name_val
  ConvertsM FUnit.conversion
    (verifyAudField json aud audOverride)
    state
    ()
    ( (useAudOverride_val = 0 ∨ useAudOverride_val = 1) ∧
      (skipAudChecks_val = 0 ∨ skipAudChecks_val = 1) ∧
      (useAudOverride_val * skipAudChecks_val = 0) ∧
      ( (∀ i : Fin MAX_AUD_KV_PAIR_LEN, field_vals[i].val < 2 ^ 8) ∧
        (name_index_val + field_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + field_len).val
      ) ∧
      ( (name_index_val + sb_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + sb_len).val
      ) ∧
      (skipAudChecks_val = 0 →
        isSubstring.accepts H payloadV payloadHash_val field_vals field_len name_index_val ∧
        isSubstring.accepts H (stringBodies_val.map fun b ↦ if b then 1 else 0) payloadHash_val
          (sb_vals.map fun b ↦ if b then 1 else 0)
          sb_len name_index_val
      ) ∧
      (bracketsDepthMap_val.extract name_index_val.val (name_index_val + field_len).val).sum = 0 ∧
      ( -- (∀ i : Fin MAX_AUD_KV_PAIR_LEN, field_vals[i].val < 2^8) ∧
        (∀ i : Fin MAX_AUD_NAME_LEN, audNameV[i].val < 2^8) ∧
        (∀ i : Fin MAX_AUD_VALUE_LEN, audValV[i].val < 2^8) ∧

        (value_index_val - 1).val < MAX_AUD_KV_PAIR_LEN ∧
        (value_index_val + audVal_val.length).val < MAX_AUD_KV_PAIR_LEN ∧
        0 < (name_val.length + 2) ∧ (name_val.length + 2) ≤ MAX_AUD_KV_PAIR_LEN ∧ colon_index_val.val < MAX_AUD_KV_PAIR_LEN ∧
        0 < (colon_index_val + 1).val ∧ (colon_index_val + 1).val ≤ MAX_AUD_KV_PAIR_LEN ∧
        -- (value_index_val - 1).val < MAX_AUD_KV_PAIR_LEN ∧  -- redundant
        0 < (value_index_val + audVal_val.length + 1).val ∧ (value_index_val + audVal_val.length + 1).val ≤ MAX_AUD_KV_PAIR_LEN ∧ (field_len - 1).val < MAX_AUD_KV_PAIR_LEN ∧
        1 < MAX_AUD_KV_PAIR_LEN ∧ 1 < (name_val.length + 1) ∧
        value_index_val.val < MAX_AUD_KV_PAIR_LEN ∧ value_index_val.val < (value_index_val + audVal_val.length).val ∧

        parseJWTFieldWithQuotedValue.parses H field_vals field_len audNameV name_val.length audValV audVal_val.length
          sb_vals
          colon_index_val
          value_index_val
          (skipAudChecks_val == 1)
      ) ∧
      (skipAudChecks_val = 0 → name_val = "aud")
    )
:= by sorry

end verifyAudField
