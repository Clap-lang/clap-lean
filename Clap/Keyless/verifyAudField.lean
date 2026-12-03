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
import Clap.Keyless.verifyQuotedField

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
  -- Required by `assertFieldName.convertsM_string`'s encoding-injectivity side conditions.
  (h_name_len : name_val.length < MAX_AUD_NAME_LEN)
  (h_name_chars : ∀ c ∈ name_val.toList, c.toNat < 256)
  :
  let audVal_val := if useAudOverride_val = 1 then overrideAudValue_val else privateAudValue_val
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
:= by
  intro audVal_val h_sum_bound payloadV audValV audNameV
  have h_n_bn254 : MAX_JWT_PAYLOAD_LEN < bn254 := by decide
  have hw_minBits : 2 ^ (minBits' MAX_JWT_PAYLOAD_LEN + 1) < bn254 := by
    have h11 : minBits' MAX_JWT_PAYLOAD_LEN ≤ 11 := by
      unfold minBits'
      split
      · omega
      · rename_i hx
        have hx11 : MAX_JWT_PAYLOAD_LEN < 2 ^ 11 := by decide
        have := (Nat.log2_lt hx).mpr hx11
        omega
    have h2 : (2:ℕ) ^ (minBits' MAX_JWT_PAYLOAD_LEN + 1) ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4096 : (2:ℕ) ^ 12 < bn254 := by decide
    omega
  have hb8 : ∀ (b : Bool), (if b then (1 : ZMod bn254) else 0).val < 2 ^ 8 := by
    intro b; cases b <;> decide
  have h_len_bound : MAX_AUD_KV_PAIR_LEN ≤ HashToField.maxNumBytes := by decide
  have h_2_20_lt : (2:ℕ) ^ 20 < bn254 := by decide
  have h_name_len_bn254 : name_val.length < bn254 := by omega
  have h_audVal_len_bn254 : audVal_val.length < bn254 := by omega
  have h_sum_len_bn254 : name_val.length + audVal_val.length < bn254 := by omega
  have h_name_len_w' : ((name_val.length : ZMod bn254)).val < 2 ^ 20 := by
    rw [ZMod.val_natCast_of_lt h_name_len_bn254]; omega
  have h_sum_len_w' : ((name_val.length : ZMod bn254) + (audVal_val.length : ZMod bn254)).val < 2 ^ 20 := by
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt h_sum_len_bn254]; omega
  -- Bridge the two Nat/ZMod spellings of `name_val.length`-arithmetic that appear in
  -- `parseJWTFieldWithQuotedValue.parses`'s block (as `(name_len + k).val`) versus the public
  -- spec (as the plain Nat `name_val.length + k`). Both sides agree unconditionally since
  -- `name_val.length < MAX_AUD_NAME_LEN` keeps every sum far below `bn254`.
  have h_42_lt_bn254 : (42 : ℕ) < bn254 := by decide
  have h_namelen_lt_40 : name_val.length < 40 := h_name_len
  have h_namelen2_bn254 : name_val.length + 2 < bn254 := by omega
  have h_namelen1_bn254 : name_val.length + 1 < bn254 := by omega
  have h_namelen2_eq : ((name_val.length : ZMod bn254) + 2).val = name_val.length + 2 := by
    have hcast : ((name_val.length : ZMod bn254) + 2) = ((name_val.length + 2 : ℕ) : ZMod bn254) := by
      push_cast; ring
    rw [hcast, ZMod.val_natCast_of_lt h_namelen2_bn254]
  have h_namelen1_eq : ((name_val.length : ZMod bn254) + 1).val = name_val.length + 1 := by
    have hcast : ((name_val.length : ZMod bn254) + 1) = ((name_val.length + 1 : ℕ) : ZMod bn254) := by
      push_cast; ring
    rw [hcast, ZMod.val_natCast_of_lt h_namelen1_bn254]
  unfold verifyAudField
  -- Work directly against the live goal throughout: supply the fourteen-stage chain's
  -- `constraints1` explicitly up front (its own fifth ConvertsM field is a genuinely free
  -- implicit with nothing else to pin it down), then discharge the first subgoal with
  -- `apply convertsM_bind_and hK` applied directly to the live goal, stage by stage — never a
  -- separately-built combined term matched against the goal at the end. Building the combined
  -- term first (`have hWhole := convertsM_bind_and h1 (convertsM_bind_and h2 (...))`, then
  -- `refine convertsM_of_convertsM hWhole rfl ?_`) forces the kernel to decide whether the
  -- *built* term's action is defeq to the goal's own (separately unfolded) do-block — in effect
  -- simulating the whole `ClapM` builder computation. `apply` against a goal that is already
  -- headed by the right `Bind.bind` needs only a cheap, structural, one-constructor-at-a-time
  -- match. Same recipe as `Clap/Lang/Data/JWT/parseJWTFieldSharedLogic.lean` and
  -- `Clap/Lang/Data/Base64Len/base64UrlLookup.lean`.
  refine convertsM_of_convertsM (constraints1 :=
      (useAudOverride_val = 0 ∨ useAudOverride_val = 1) ∧
      (skipAudChecks_val = 0 ∨ skipAudChecks_val = 1) ∧
      -- Stage 3 (`mkMul`, `eq0`), stage 4 (`mkF`, `eq`), stage 5 (`mkF`, `eq`): each atomic
      -- sub-action gets its own flat top-level conjunct, matching the do-block's true
      -- right-associated shape (`mkMul ... >>= fun r => eq0 r >>= fun _ => ...`), never grouped
      -- pairwise as `(True ∧ ...)` in one slot — that would state a joint `mkMul ... >>= eq0`
      -- fact the goal never actually has.
      True ∧
      (skipAudChecks_val * useAudOverride_val = 0) ∧
      True ∧
      True ∧
      True ∧
      True ∧
      True ∧
      True ∧
      ( (∀ i : Fin MAX_AUD_KV_PAIR_LEN, field_vals[i].val < 2 ^ 8) ∧
        (name_index_val + field_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + field_len).val
      ) ∧
      ( Bool.not (skipAudChecks_val == 1) = true →
        isSubstring.accepts H payloadV payloadHash_val field_vals field_len name_index_val = true
      ) ∧
      ( (∀ i : Fin MAX_AUD_KV_PAIR_LEN,
          (sb_vals.map fun (b : Bool) ↦ if b then (1 : ZMod bn254) else 0)[i].val < 2 ^ 8) ∧
        (name_index_val + sb_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + sb_len).val
      ) ∧
      ( Bool.not (skipAudChecks_val == 1) = true →
        isSubstring.accepts H (stringBodies_val.map fun b ↦ if b then 1 else 0) payloadHash_val
          (sb_vals.map fun b ↦ if b then 1 else 0) sb_len name_index_val = true
      ) ∧
      ( (name_index_val + field_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + field_len).val ∧
        (bracketsDepthMap_val.extract name_index_val.val (name_index_val + field_len).val).sum = 0
      ) ∧
      ( (∀ i : Fin MAX_AUD_KV_PAIR_LEN, field_vals[i].val < 2 ^ 8) ∧
        (∀ i : Fin MAX_AUD_NAME_LEN, audNameV[i].val < 2 ^ 8) ∧
        (∀ i : Fin MAX_AUD_VALUE_LEN, audValV[i].val < 2 ^ 8) ∧
        (value_index_val - 1).val < MAX_AUD_KV_PAIR_LEN ∧
        (value_index_val + audVal_val.length).val < MAX_AUD_KV_PAIR_LEN ∧
        0 < ((name_val.length : ZMod bn254) + 2).val ∧
        ((name_val.length : ZMod bn254) + 2).val ≤ MAX_AUD_KV_PAIR_LEN ∧
        colon_index_val.val < MAX_AUD_KV_PAIR_LEN ∧
        0 < (colon_index_val + 1).val ∧
        (colon_index_val + 1).val ≤ MAX_AUD_KV_PAIR_LEN ∧
        (value_index_val - 1).val < MAX_AUD_KV_PAIR_LEN ∧
        0 < (value_index_val + audVal_val.length + 1).val ∧
        (value_index_val + audVal_val.length + 1).val ≤ MAX_AUD_KV_PAIR_LEN ∧
        (field_len - 1).val < MAX_AUD_KV_PAIR_LEN ∧
        1 < MAX_AUD_KV_PAIR_LEN ∧
        1 < ((name_val.length : ZMod bn254) + 1).val ∧
        value_index_val.val < MAX_AUD_KV_PAIR_LEN ∧
        value_index_val.val < (value_index_val + audVal_val.length).val ∧
        parseJWTFieldWithQuotedValue.parses H field_vals field_len audNameV name_val.length audValV
          audVal_val.length sb_vals colon_index_val value_index_val (skipAudChecks_val == 1)
      ) ∧
      ( Bool.not (skipAudChecks_val == 1) = true → (name_val == "aud") = true )
    ) ?_ rfl ?hiff
  case hiff =>
    constructor
    · rintro ⟨hc1, hc2, -, hc3, -, -, -, -, -, -, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩
      have h_bridge : (Bool.not (skipAudChecks_val == 1) = true) ↔ skipAudChecks_val = 0 := by
        rcases hc2 with rfl | rfl <;> decide
      obtain ⟨-, p2, p3, p4, p5, p6, p7, p8, p9, p10, -, p12, p13, p14, p15, p16, p17, p18, p19⟩ := hc13
      refine ⟨hc1, hc2, by rw [mul_comm]; exact hc3, hc8, ⟨hc10.2.1, hc10.2.2.2⟩, ?_, hc12.2.2.2,
        ⟨p2, p3, p4, p5, h_namelen2_eq ▸ p6, h_namelen2_eq ▸ p7, p8, p9, p10, p12, p13, p14, p15,
          h_namelen1_eq ▸ p16, p17, p18, p19⟩,
        ?_⟩
      · intro h0
        exact ⟨hc9 (h_bridge.mpr h0), hc11 (h_bridge.mpr h0)⟩
      · intro h0
        have := hc14 (h_bridge.mpr h0)
        simpa using this
    · rintro ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
      have h_bridge : (Bool.not (skipAudChecks_val == 1) = true) ↔ skipAudChecks_val = 0 := by
        rcases hc2 with rfl | rfl <;> decide
      have hByteSb : ∀ i : Fin MAX_AUD_KV_PAIR_LEN,
          (sb_vals.map fun (b : Bool) ↦ if b then (1 : ZMod bn254) else 0)[i].val < 2 ^ 8 := by
        intro i
        simp only [Fin.getElem_fin, Vector.getElem_map]
        exact hb8 sb_vals[i]
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17⟩ := hc8
      refine ⟨hc1, hc2, True.intro, by rw [mul_comm]; exact hc3, True.intro, True.intro,
        True.intro, True.intro, True.intro, True.intro, hc4, ?_,
        ⟨hByteSb, hc5.1, hc4.2.2.1, hc5.2⟩, ?_, ⟨hc4.2.1, hc4.2.2.1, hc4.2.2.2, hc7⟩,
        ⟨hc4.1, g1, g2, g3, g4, h_namelen2_eq.symm ▸ g5, h_namelen2_eq.symm ▸ g6, g7, g8, g9, g3,
          g10, g11, g12, g13, h_namelen1_eq.symm ▸ g14, g15, g16, g17⟩,
        ?_⟩
      · intro h0
        exact (hc6 (h_bridge.mp h0)).1
      · intro h0
        exact (hc6 (h_bridge.mp h0)).2
      · intro h0
        have := hc9 (h_bridge.mp h0)
        simpa using this
  -- Stage 1: `FB.assertBool audOverride.useAudOverride`.
  have h1 := FB.assertBool.convertsM h_useAudOverride
  replace h_useAudOverride := converts_skip h1 h_useAudOverride
  replace h_skipAudChecks := converts_skip h1 h_skipAudChecks
  replace h_field_val := converts_skip h1 h_field_val
  replace h_sb_val := converts_skip h1 h_sb_val
  replace h_sb_len := converts_skip h1 h_sb_len
  replace h_field_len := converts_skip h1 h_field_len
  replace h_name := converts_skip h1 h_name
  replace h_ci := converts_skip h1 h_ci
  replace h_vi := converts_skip h1 h_vi
  replace h_ni := converts_skip h1 h_ni
  replace h_payload := converts_skip h1 h_payload
  replace h_payloadHash := converts_skip h1 h_payloadHash
  replace h_stringBodies := converts_skip h1 h_stringBodies
  replace h_bracketsDepthMap := converts_skip h1 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip h1 h_privateAudValue
  replace h_overrideAudValue := converts_skip h1 h_overrideAudValue
  apply convertsM_bind_and h1
  clear h1

  -- Stage 2: `FB.assertBool audOverride.skipAudChecks`.
  have h2 := FB.assertBool.convertsM h_skipAudChecks
  replace h_useAudOverride := converts_skip h2 h_useAudOverride
  replace h_skipAudChecks := converts_skip h2 h_skipAudChecks
  replace h_field_val := converts_skip h2 h_field_val
  replace h_sb_val := converts_skip h2 h_sb_val
  replace h_sb_len := converts_skip h2 h_sb_len
  replace h_field_len := converts_skip h2 h_field_len
  replace h_name := converts_skip h2 h_name
  replace h_ci := converts_skip h2 h_ci
  replace h_vi := converts_skip h2 h_vi
  replace h_ni := converts_skip h2 h_ni
  replace h_payload := converts_skip h2 h_payload
  replace h_payloadHash := converts_skip h2 h_payloadHash
  replace h_stringBodies := converts_skip h2 h_stringBodies
  replace h_bracketsDepthMap := converts_skip h2 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip h2 h_privateAudValue
  replace h_overrideAudValue := converts_skip h2 h_overrideAudValue
  apply convertsM_bind_and h2
  clear h2

  -- Stage 3: `eq0 (← audOverride.skipAudChecks * audOverride.useAudOverride)`. The `←` desugars
  -- to two SEPARATE, right-associated binds (`mkMul ... >>= fun r => eq0 r >>= rest`), never one
  -- joint `mkMul ... >>= eq0` term — apply each atomically, matching the goal's true shape
  -- exactly, rather than pre-combining them into one fact via `convertsM_bind_and` first (which
  -- would state a *different*, left-grouped term the goal never actually has).
  have hMul := mkMul.convertsM h_skipAudChecks h_useAudOverride
  replace h_useAudOverride := converts_skip hMul h_useAudOverride
  replace h_skipAudChecks := converts_skip hMul h_skipAudChecks
  replace h_field_val := converts_skip hMul h_field_val
  replace h_sb_val := converts_skip hMul h_sb_val
  replace h_sb_len := converts_skip hMul h_sb_len
  replace h_field_len := converts_skip hMul h_field_len
  replace h_name := converts_skip hMul h_name
  replace h_ci := converts_skip hMul h_ci
  replace h_vi := converts_skip hMul h_vi
  replace h_ni := converts_skip hMul h_ni
  replace h_payload := converts_skip hMul h_payload
  replace h_payloadHash := converts_skip hMul h_payloadHash
  replace h_stringBodies := converts_skip hMul h_stringBodies
  replace h_bracketsDepthMap := converts_skip hMul h_bracketsDepthMap
  replace h_privateAudValue := converts_skip hMul h_privateAudValue
  replace h_overrideAudValue := converts_skip hMul h_overrideAudValue
  apply convertsM_bind_and hMul
  have hEq0 := eq0.convertsM hMul.result
  clear hMul
  replace h_useAudOverride := converts_skip hEq0 h_useAudOverride
  replace h_skipAudChecks := converts_skip hEq0 h_skipAudChecks
  replace h_field_val := converts_skip hEq0 h_field_val
  replace h_sb_val := converts_skip hEq0 h_sb_val
  replace h_sb_len := converts_skip hEq0 h_sb_len
  replace h_field_len := converts_skip hEq0 h_field_len
  replace h_name := converts_skip hEq0 h_name
  replace h_ci := converts_skip hEq0 h_ci
  replace h_vi := converts_skip hEq0 h_vi
  replace h_ni := converts_skip hEq0 h_ni
  replace h_payload := converts_skip hEq0 h_payload
  replace h_payloadHash := converts_skip hEq0 h_payloadHash
  replace h_stringBodies := converts_skip hEq0 h_stringBodies
  replace h_bracketsDepthMap := converts_skip hEq0 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip hEq0 h_privateAudValue
  replace h_overrideAudValue := converts_skip hEq0 h_overrideAudValue
  apply convertsM_bind_and hEq0
  clear hEq0
  -- Opacify the post-stage-3 state as `s3`: `mkF.convertsM` (stages 4/5) takes no `Converts`
  -- hypothesis to pin its `state` from, so it needs an explicit ascription, and this keeps that
  -- ascription short instead of re-spelling the nested `.getState`/`.getResult` chain.
  generalize hS3 :
    (eq0
      ((mkMul audOverride.skipAudChecks audOverride.useAudOverride).getResult
        ((FB.assertBool audOverride.skipAudChecks).getState
            ((FB.assertBool audOverride.useAudOverride).getState state)).numAlloc
        ((FB.assertBool audOverride.skipAudChecks).getState
            ((FB.assertBool audOverride.useAudOverride).getState state)).σ)).getState
      ((mkMul audOverride.skipAudChecks audOverride.useAudOverride).getState
        ((FB.assertBool audOverride.skipAudChecks).getState
          ((FB.assertBool audOverride.useAudOverride).getState state)))
    = s3 at *

  -- Stage 4: `skipAudChecksB ← eq (← mkF 1) audOverride.skipAudChecks`. Same two-atomic-binds
  -- split as stage 3.
  have hMkF1 : ConvertsM F.conversion (mkF (1 : ZMod bn254)) s3 (1 : ZMod bn254) True :=
    mkF.convertsM
  replace h_useAudOverride := converts_skip hMkF1 h_useAudOverride
  -- (`h_skipAudChecks` stays in its pre-`hMkF1` form: it's consumed exactly once, below, to
  -- build `hEq4`, which supersedes it — the original `h_skipAudChecks` is never needed again.)
  replace h_field_val := converts_skip hMkF1 h_field_val
  replace h_sb_val := converts_skip hMkF1 h_sb_val
  replace h_sb_len := converts_skip hMkF1 h_sb_len
  replace h_field_len := converts_skip hMkF1 h_field_len
  replace h_name := converts_skip hMkF1 h_name
  replace h_ci := converts_skip hMkF1 h_ci
  replace h_vi := converts_skip hMkF1 h_vi
  replace h_ni := converts_skip hMkF1 h_ni
  replace h_payload := converts_skip hMkF1 h_payload
  replace h_payloadHash := converts_skip hMkF1 h_payloadHash
  replace h_stringBodies := converts_skip hMkF1 h_stringBodies
  replace h_bracketsDepthMap := converts_skip hMkF1 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip hMkF1 h_privateAudValue
  replace h_overrideAudValue := converts_skip hMkF1 h_overrideAudValue
  apply convertsM_bind_and hMkF1
  have hEq4 := eq.convertsM hMkF1.result (converts_skip hMkF1 h_skipAudChecks)
  clear hMkF1
  have h_skipB_eq : ((1 : ZMod bn254) == skipAudChecks_val) = (skipAudChecks_val == 1) := by
    by_cases h : skipAudChecks_val = 1
    · simp [h]
    · have h' : ¬ ((1 : ZMod bn254) = skipAudChecks_val) := fun hc => h hc.symm
      simp [h, h']
  rw [h_skipB_eq] at hEq4
  replace h_useAudOverride := converts_skip hEq4 h_useAudOverride
  replace h_field_val := converts_skip hEq4 h_field_val
  replace h_sb_val := converts_skip hEq4 h_sb_val
  replace h_sb_len := converts_skip hEq4 h_sb_len
  replace h_field_len := converts_skip hEq4 h_field_len
  replace h_name := converts_skip hEq4 h_name
  replace h_ci := converts_skip hEq4 h_ci
  replace h_vi := converts_skip hEq4 h_vi
  replace h_ni := converts_skip hEq4 h_ni
  replace h_payload := converts_skip hEq4 h_payload
  replace h_payloadHash := converts_skip hEq4 h_payloadHash
  replace h_stringBodies := converts_skip hEq4 h_stringBodies
  replace h_bracketsDepthMap := converts_skip hEq4 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip hEq4 h_privateAudValue
  replace h_overrideAudValue := converts_skip hEq4 h_overrideAudValue
  have h_skipAudChecksB := hEq4.result
  apply convertsM_bind_and hEq4
  clear hEq4
  -- Opacify the post-stage-4 state as `s4`, needed for stage 5's `mkF.convertsM` ascription.
  generalize hS4 :
    (eq ((mkF (1 : ZMod bn254)).getResult s3.numAlloc s3.σ) audOverride.skipAudChecks).getState
      ((mkF (1 : ZMod bn254)).getState s3)
    = s4 at *

  -- Stage 5: `useAudOverrideB ← eq (← mkF 1) audOverride.useAudOverride`. Same shape as stage 4,
  -- with no value rewrite needed (kept raw as `1 == useAudOverride_val`, matching the original).
  have hMkF2 : ConvertsM F.conversion (mkF (1 : ZMod bn254)) s4 (1 : ZMod bn254) True :=
    mkF.convertsM
  replace h_skipAudChecksB := converts_skip hMkF2 h_skipAudChecksB
  replace h_field_val := converts_skip hMkF2 h_field_val
  replace h_sb_val := converts_skip hMkF2 h_sb_val
  replace h_sb_len := converts_skip hMkF2 h_sb_len
  replace h_field_len := converts_skip hMkF2 h_field_len
  replace h_name := converts_skip hMkF2 h_name
  replace h_ci := converts_skip hMkF2 h_ci
  replace h_vi := converts_skip hMkF2 h_vi
  replace h_ni := converts_skip hMkF2 h_ni
  replace h_payload := converts_skip hMkF2 h_payload
  replace h_payloadHash := converts_skip hMkF2 h_payloadHash
  replace h_stringBodies := converts_skip hMkF2 h_stringBodies
  replace h_bracketsDepthMap := converts_skip hMkF2 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip hMkF2 h_privateAudValue
  replace h_overrideAudValue := converts_skip hMkF2 h_overrideAudValue
  apply convertsM_bind_and hMkF2
  have hEq5 := eq.convertsM hMkF2.result (converts_skip hMkF2 h_useAudOverride)
  clear hMkF2
  replace h_field_val := converts_skip hEq5 h_field_val
  replace h_sb_val := converts_skip hEq5 h_sb_val
  replace h_sb_len := converts_skip hEq5 h_sb_len
  replace h_field_len := converts_skip hEq5 h_field_len
  replace h_name := converts_skip hEq5 h_name
  replace h_ci := converts_skip hEq5 h_ci
  replace h_vi := converts_skip hEq5 h_vi
  replace h_ni := converts_skip hEq5 h_ni
  replace h_payload := converts_skip hEq5 h_payload
  replace h_payloadHash := converts_skip hEq5 h_payloadHash
  replace h_stringBodies := converts_skip hEq5 h_stringBodies
  replace h_bracketsDepthMap := converts_skip hEq5 h_bracketsDepthMap
  replace h_privateAudValue := converts_skip hEq5 h_privateAudValue
  replace h_overrideAudValue := converts_skip hEq5 h_overrideAudValue
  replace h_skipAudChecksB := converts_skip hEq5 h_skipAudChecksB
  have h_useAudOverrideB := hEq5.result
  apply convertsM_bind_and hEq5
  clear hEq5

  -- Stage 6: `performAudChecks ← not skipAudChecksB`.
  have h6 := not.convertsM h_skipAudChecksB
  replace h_field_val := converts_skip h6 h_field_val
  replace h_sb_val := converts_skip h6 h_sb_val
  replace h_sb_len := converts_skip h6 h_sb_len
  replace h_field_len := converts_skip h6 h_field_len
  replace h_name := converts_skip h6 h_name
  replace h_ci := converts_skip h6 h_ci
  replace h_vi := converts_skip h6 h_vi
  replace h_ni := converts_skip h6 h_ni
  replace h_payload := converts_skip h6 h_payload
  replace h_payloadHash := converts_skip h6 h_payloadHash
  replace h_stringBodies := converts_skip h6 h_stringBodies
  replace h_bracketsDepthMap := converts_skip h6 h_bracketsDepthMap
  replace h_overrideAudValue := converts_skip h6 h_overrideAudValue
  replace h_privateAudValue := converts_skip h6 h_privateAudValue
  replace h_skipAudChecksB := converts_skip h6 h_skipAudChecksB
  replace h_useAudOverrideB := converts_skip h6 h_useAudOverrideB
  have h_performAudChecks := h6.result
  apply convertsM_bind_and h6
  clear h6

  -- Stage 7: `audValue ← muxFString useAudOverrideB audOverride.overrideAudValue audOverride.privateAudValue`.
  have h7 := muxFString.convertsM h_useAudOverrideB h_overrideAudValue h_privateAudValue
  have h_audVal_eq :
      (if ((1 : ZMod bn254) == useAudOverride_val) = true then overrideAudValue_val
        else privateAudValue_val) = audVal_val := by
    have hiff : (((1 : ZMod bn254) == useAudOverride_val) = true) ↔ useAudOverride_val = 1 := by
      rw [beq_iff_eq, eq_comm]
    simp only [hiff]
    rfl
  rw [h_audVal_eq] at h7
  replace h_field_val := converts_skip h7 h_field_val
  replace h_sb_val := converts_skip h7 h_sb_val
  replace h_sb_len := converts_skip h7 h_sb_len
  replace h_field_len := converts_skip h7 h_field_len
  replace h_name := converts_skip h7 h_name
  replace h_ci := converts_skip h7 h_ci
  replace h_vi := converts_skip h7 h_vi
  replace h_ni := converts_skip h7 h_ni
  replace h_payload := converts_skip h7 h_payload
  replace h_payloadHash := converts_skip h7 h_payloadHash
  replace h_stringBodies := converts_skip h7 h_stringBodies
  replace h_bracketsDepthMap := converts_skip h7 h_bracketsDepthMap
  replace h_skipAudChecksB := converts_skip h7 h_skipAudChecksB
  replace h_performAudChecks := converts_skip h7 h_performAudChecks
  have h_audValue := h7.result
  apply convertsM_bind_and h7
  clear h7

  -- From here, `audEff.field/.fieldStringBodies/.nameIndex` are definitionally `aud.field/....`
  -- (only `.value` was overridden by stage 7), so the remaining gadgets can be built directly
  -- against `aud.*` — no separate `audEff` reconstruction is needed at all.

  -- Stage 8: `field_passes ← FString.isSubstring … aud.field aud.nameIndex`. Atomic (a single
  -- gadget call), so `apply` first (against the still-concrete goal, cheap congruence against
  -- the same head constant `isSubstring`), then opacify for the stages that follow.
  have h8 := FString.isSubstring.convertsM h_H (by decide) (FString.converts_data h_payload)
    h_payloadHash h_field_val h_field_len h_ni (by decide) h_n_bn254 hw_minBits
  apply convertsM_bind_and h8
  replace h_field_val := converts_skip h8 h_field_val
  replace h_sb_val := converts_skip h8 h_sb_val
  replace h_sb_len := converts_skip h8 h_sb_len
  replace h_field_len := converts_skip h8 h_field_len
  replace h_name := converts_skip h8 h_name
  replace h_ci := converts_skip h8 h_ci
  replace h_vi := converts_skip h8 h_vi
  replace h_ni := converts_skip h8 h_ni
  replace h_payloadHash := converts_skip h8 h_payloadHash
  replace h_stringBodies := converts_skip h8 h_stringBodies
  replace h_bracketsDepthMap := converts_skip h8 h_bracketsDepthMap
  replace h_skipAudChecksB := converts_skip h8 h_skipAudChecksB
  replace h_performAudChecks := converts_skip h8 h_performAudChecks
  replace h_audValue := converts_skip h8 h_audValue
  -- Make the gadget opaque: `isSubstring` is itself a multi-stage gadget, and without this
  -- every subsequent `converts_skip`/`apply` re-embeds its whole definition, making the
  -- remaining stages increasingly expensive to elaborate.
  generalize hAction8 :
    isSubstring (by decide) json.payload.data json.payloadHash aud.field aud.nameIndex
      = action8 at *

  -- Stage 9: `FB.conditionallyAssert performAudChecks field_passes`.
  have h9 := FB.conditionallyAssert.convertsM h_performAudChecks h8.result
  clear h8
  apply convertsM_bind_and h9
  replace h_field_val := converts_skip h9 h_field_val
  replace h_sb_val := converts_skip h9 h_sb_val
  replace h_sb_len := converts_skip h9 h_sb_len
  replace h_field_len := converts_skip h9 h_field_len
  replace h_name := converts_skip h9 h_name
  replace h_ci := converts_skip h9 h_ci
  replace h_vi := converts_skip h9 h_vi
  replace h_ni := converts_skip h9 h_ni
  replace h_payloadHash := converts_skip h9 h_payloadHash
  replace h_stringBodies := converts_skip h9 h_stringBodies
  replace h_bracketsDepthMap := converts_skip h9 h_bracketsDepthMap
  replace h_skipAudChecksB := converts_skip h9 h_skipAudChecksB
  replace h_performAudChecks := converts_skip h9 h_performAudChecks
  replace h_audValue := converts_skip h9 h_audValue
  clear h9

  -- Stage 10: `sb_passes ← FString.isSubstring … aud.fieldStringBodies aud.nameIndex`.
  have h10 := FString.isSubstring.convertsM h_H (by decide) (FVec.converts_of_FArray_converts h_stringBodies)
    h_payloadHash (FVec.converts_of_FArray_converts h_sb_val) h_sb_len h_ni (by decide) h_n_bn254 hw_minBits
  apply convertsM_bind_and h10
  replace h_field_val := converts_skip h10 h_field_val
  replace h_sb_val := converts_skip h10 h_sb_val
  replace h_sb_len := converts_skip h10 h_sb_len
  replace h_field_len := converts_skip h10 h_field_len
  replace h_name := converts_skip h10 h_name
  replace h_ci := converts_skip h10 h_ci
  replace h_vi := converts_skip h10 h_vi
  replace h_ni := converts_skip h10 h_ni
  replace h_bracketsDepthMap := converts_skip h10 h_bracketsDepthMap
  replace h_skipAudChecksB := converts_skip h10 h_skipAudChecksB
  replace h_performAudChecks := converts_skip h10 h_performAudChecks
  replace h_audValue := converts_skip h10 h_audValue
  generalize hAction10 :
    isSubstring (by decide) json.stringBodies.data json.payloadHash aud.fieldStringBodies aud.nameIndex
      = action10 at *

  -- Stage 11: `FB.conditionallyAssert performAudChecks sb_passes`.
  have h11 := FB.conditionallyAssert.convertsM h_performAudChecks h10.result
  clear h10
  apply convertsM_bind_and h11
  replace h_field_val := converts_skip h11 h_field_val
  replace h_sb_val := converts_skip h11 h_sb_val
  replace h_sb_len := converts_skip h11 h_sb_len
  replace h_field_len := converts_skip h11 h_field_len
  replace h_name := converts_skip h11 h_name
  replace h_ci := converts_skip h11 h_ci
  replace h_vi := converts_skip h11 h_vi
  replace h_ni := converts_skip h11 h_ni
  replace h_bracketsDepthMap := converts_skip h11 h_bracketsDepthMap
  replace h_skipAudChecksB := converts_skip h11 h_skipAudChecksB
  replace h_performAudChecks := converts_skip h11 h_performAudChecks
  replace h_audValue := converts_skip h11 h_audValue
  clear h11

  -- Stage 12: `enforceNotNested aud.nameIndex aud.field.len json.bracketsDepthMap`.
  have h12 := enforceNotNested.convertsM h_ni h_field_len h_bracketsDepthMap h_n_bn254 hw_minBits
  apply convertsM_bind_and h12
  replace h_field_val := converts_skip h12 h_field_val
  replace h_sb_val := converts_skip h12 h_sb_val
  replace h_field_len := converts_skip h12 h_field_len
  replace h_ci := converts_skip h12 h_ci
  replace h_vi := converts_skip h12 h_vi
  replace h_name := converts_skip h12 h_name
  replace h_skipAudChecksB := converts_skip h12 h_skipAudChecksB
  replace h_performAudChecks := converts_skip h12 h_performAudChecks
  replace h_audValue := converts_skip h12 h_audValue
  clear h12
  generalize hAction12 :
    enforceNotNested aud.nameIndex aud.field.len json.bracketsDepthMap = action12 at *

  -- Stage 13: `parseJWTFieldWithQuotedValue { aud with value := audValue } (by decide) (by decide) skipAudChecksB`.
  -- Reconstruct the goal's own (non-monadic) `audEff := { aud with value := audValue }` exactly
  -- (confirmed against the live goal via `extract_goal`), so this stage's action term matches
  -- the goal verbatim instead of re-spelling it.
  let audEff : JWT.QuotedFieldInput bn254 MAX_AUD_KV_PAIR_LEN MAX_AUD_NAME_LEN MAX_AUD_VALUE_LEN :=
    { aud with
      value :=
        (muxFString
            ((eq ((mkF (1 : ZMod bn254)).getResult s4.numAlloc s4.σ) audOverride.useAudOverride).getResult
              ((mkF (1 : ZMod bn254)).getState s4).numAlloc ((mkF (1 : ZMod bn254)).getState s4).σ)
            audOverride.overrideAudValue audOverride.privateAudValue).getResult
          ((Lang.not
                  ((eq ((mkF (1 : ZMod bn254)).getResult s3.numAlloc s3.σ) audOverride.skipAudChecks).getResult
                    ((mkF (1 : ZMod bn254)).getState s3).numAlloc ((mkF (1 : ZMod bn254)).getState s3).σ)).getState
              ((eq ((mkF (1 : ZMod bn254)).getResult s4.numAlloc s4.σ) audOverride.useAudOverride).getState
                ((mkF (1 : ZMod bn254)).getState s4))).numAlloc
          ((Lang.not
                  ((eq ((mkF (1 : ZMod bn254)).getResult s3.numAlloc s3.σ) audOverride.skipAudChecks).getResult
                    ((mkF (1 : ZMod bn254)).getState s3).numAlloc ((mkF (1 : ZMod bn254)).getState s3).σ)).getState
              ((eq ((mkF (1 : ZMod bn254)).getResult s4.numAlloc s4.σ) audOverride.useAudOverride).getState
                ((mkF (1 : ZMod bn254)).getState s4))).σ }
  have h13 := parseJWTFieldWithQuotedValue.convertsM (quoted := audEff)
    h_H (by decide) (by decide)
    h_field_val h_sb_val h_field_len (FString.converts_data h_name) (FString.converts_len h_name)
    (FString.converts_data h_audValue) (FString.converts_len h_audValue)
    h_ci h_vi h_skipAudChecksB
    h_name_len_w' h_colon_index_w h_value_index_w h_field_len_w h_sum_len_w' h_len_bound
  apply convertsM_bind_and h13
  replace h_name := converts_skip h13 h_name
  replace h_performAudChecks := converts_skip h13 h_performAudChecks
  clear h13

  -- Stage 14: `assertFieldName aud.name "aud" performAudChecks`.
  have h14 := assertFieldName.convertsM_string (expected := "aud") h_name h_performAudChecks
    h_name_len (by decide) h_name_chars (by decide) (by decide)
  exact h14

/-- Nondeterminism is only present when we don't skip the checks. Therefore we
only care about the `skipAudChecks_val = 0` case.

Under that case, the shape of the two `isSubstring.accepts` calls and the
`parseJWTFieldWithQuotedValue.parses` call becomes the same as for
`verifyQuotedField`, so `verifyQuotedField.sound`/`.complete` apply by pure
instantiation — hence `abbrev`, not a new proof. -/

abbrev sound :=
  @verifyQuotedField.sound
    (payloadLen := MAX_JWT_PAYLOAD_LEN)
    (fieldLen := MAX_AUD_KV_PAIR_LEN)
    (nameLen := MAX_AUD_NAME_LEN)
    (valueLen := MAX_AUD_VALUE_LEN)

abbrev complete :=
  @verifyQuotedField.complete
    (payloadLen := MAX_JWT_PAYLOAD_LEN)
    (fieldLen := MAX_AUD_KV_PAIR_LEN)
    (nameLen := MAX_AUD_NAME_LEN)
    (valueLen := MAX_AUD_VALUE_LEN)

end verifyAudField
