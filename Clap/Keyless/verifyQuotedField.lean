import Clap.RandomOracle.HashFn
import Clap.Lang.Poseidon.Computes
import Clap.Lang.Data.FString.isSubstring
import Clap.Lang.Data.JWT.enforceNotNested
import Clap.Lang.Data.JWT.parseJWTFieldWithQuotedValue
import Clap.Lang.Data.HashToField.hashBytesToField
import Clap.Keyless.Input
import Clap.Lang.Poseidon.Poseidon

open Clap Lang FString FArray FVec Primes

/-- Verify a quoted JWT field: substring check, not-nested check, field parsing. -/
def verifyQuotedField {maxPairLen maxNameLen maxValueLen : ℕ}
    (h_name : maxNameLen ≤ maxPairLen)
    (h_value : maxValueLen ≤ maxPairLen)
    (h_pair : maxPairLen ≤ MAX_JWT_PAYLOAD_LEN)
    (json : JSONStructure bn254)
    (inp : JWT.QuotedFieldInput bn254 maxPairLen maxNameLen maxValueLen) :
    ClapM bn254 Unit
:= do
  -- Assert field is a substring of the decoded JWT payload
  FString.assertIsSubstring h_pair json.payload.data json.payloadHash
    inp.field
    inp.nameIndex
  -- Assert fieldStringBodies is a substring of stringBodies at the same index
  -- CIRCOM: AssertIsSubstring(stringBodies, jwt_payload_hash, x_field_string_bodies, x_field_len, x_index)
  FString.assertIsSubstring h_pair json.stringBodies.data json.payloadHash
    inp.fieldStringBodies
    inp.nameIndex
  -- Assert field is not inside nested brackets
  enforceNotNested inp.nameIndex inp.field.len json.bracketsDepthMap
  -- Parse the field structure with quoted value
  parseJWTFieldWithQuotedValue inp h_name h_value (← FB.ofBool false)

namespace verifyQuotedField

open Poseidon RandomOracle

-- Poseidon is opaque to this proof (it sits beneath `assertIsSubstring`/`hashBytesToField`),
-- as in `Data/HashToField/hashElemsToField.lean` and `Keyless/computeJSONStructure.lean`.
attribute [local irreducible] Clap.Lang.Poseidon.poseidonBN254

/-- The four-stage `do`-chain behind `verifyQuotedField`, stated over four fully abstract `Unit`
actions, known only via their `ConvertsM` facts — never through `assertIsSubstring` /
`enforceNotNested` / the `FB.ofBool`+`parseJWTFieldWithQuotedValue` chain by name. Because
`action1`–`action4` are free variables here, nothing in this proof is headed by a concrete
gadget's definition, so chaining `convertsM_bind_and` has nothing to `whnf` through. Instantiating
this lemma with the concrete gadgets at the call site is a shallow, first-order match against the
`do` block unfolded there; it never needs to unfold what `action1`–`action4` get assigned to. See
`computeJSONStructure.bind_convertsM` for the same trick on a 3-stage, non-`Unit` chain. -/
private lemma bind_convertsM
  {state : ClapMState bn254}
  {action1 : ClapM bn254 Unit} {C1 : Prop}
  (h1 : ConvertsM FUnit.conversion action1 state () C1)
  {action2 : ClapM bn254 Unit} {C2 : Prop}
  (h2 : ConvertsM FUnit.conversion action2 (action1.getState state) () C2)
  {action3 : ClapM bn254 Unit} {C3 : Prop}
  (h3 : ConvertsM FUnit.conversion action3 (action2.getState (action1.getState state)) () C3)
  {action4 : ClapM bn254 Unit} {C4 : Prop}
  (h4 : ConvertsM FUnit.conversion action4
    (action3.getState (action2.getState (action1.getState state))) () C4)
:
  ConvertsM FUnit.conversion
    (do action1; action2; action3; action4)
    state () (C1 ∧ C2 ∧ C3 ∧ C4)
:= convertsM_bind_and h1 (convertsM_bind_and h2 (convertsM_bind_and h3 h4))

lemma convertsM {H : HashFn} (h_H : Computes H) {state : ClapMState bn254}
  {maxKVPairLen maxNameLen maxValueLen : ℕ}
  -- Circuit parameters
  (h_name_len_lt  : maxNameLen  ≤ maxKVPairLen)
  (h_value_len_lt : maxValueLen ≤ maxKVPairLen)
  (h_pair : maxKVPairLen ≤ MAX_JWT_PAYLOAD_LEN)
  {json : JSONStructure bn254}
  {quoted : JWT.QuotedFieldInput bn254 maxKVPairLen maxNameLen maxValueLen}
  -- Ideal values for `quoted : JWT.QuotedFieldInput`
  {field_vals : Vector (ZMod bn254) maxKVPairLen}
  {sb_vals    : Vector Bool         maxKVPairLen}
  {name_vals  : Vector (ZMod bn254) maxNameLen}
  {value_vals : Vector (ZMod bn254) maxValueLen}
  {name_len value_len field_len sb_len  : ZMod bn254}
  {colon_index_val value_index_val name_index_val : ZMod bn254}
  -- Ideal values for `json : JSONStructure`
  {payload_val : String}
  {payloadHash_val : ZMod bn254}
  {stringBodies_val     : Vector Bool MAX_JWT_PAYLOAD_LEN}
  {bracketsDepthMap_val : Vector (ZMod bn254) MAX_JWT_PAYLOAD_LEN}
  -- Conversion hypotheses for `quoted : JWT.QuotedFieldInput`
  (h_field_val : Converts FVec.conversion   state quoted.field.data field_vals)
  (h_sb_val    : Converts FArray.conversion state quoted.fieldStringBodies.data sb_vals)
  (h_sb_len    : Converts F.conversion      state quoted.fieldStringBodies.len sb_len)
  (h_field_len : Converts F.conversion      state quoted.field.len field_len)
  (h_name_val  : Converts FVec.conversion   state quoted.name.data name_vals)
  (h_name_len  : Converts F.conversion      state quoted.name.len name_len)
  (h_value_val : Converts FVec.conversion   state quoted.value.data value_vals)
  (h_value_len : Converts F.conversion      state quoted.value.len value_len)
  (h_ci        : Converts F.conversion      state quoted.colonIndex colon_index_val)
  (h_vi        : Converts F.conversion      state quoted.valueIndex value_index_val)
  (h_ni        : Converts F.conversion      state quoted.nameIndex name_index_val)
  -- Conversion hypotheses for `json : JSONStructure`
  (h_payload          : Converts FString.conversion state json.payload payload_val)
  (h_payloadHash      : Converts F.conversion       state json.payloadHash payloadHash_val)
  (h_stringBodies     : Converts FArray.conversion  state json.stringBodies.data stringBodies_val)
  (h_bracketsDepthMap : Converts FVec.conversion    state json.bracketsDepthMap bracketsDepthMap_val)
  -- Range bounds (`w := 20` is hard-coded in the body)
  (h_name_len_w : name_len.val < 2 ^ 20)
  (h_colon_index_w : colon_index_val.val < 2 ^ 20)
  (h_value_index_w : value_index_val.val < 2 ^ 20)
  (h_field_len_w : field_len.val < 2 ^ 20)
  (h_sum_len_w : (name_len + value_len).val < 2 ^ 20)
  -- Required:
  (h_len_bound    : maxKVPairLen ≤ HashToField.maxNumBytes)
  :
  let payloadV := encodeV (p := bn254) MAX_JWT_PAYLOAD_LEN payload_val
  ConvertsM FUnit.conversion
    (verifyQuotedField h_name_len_lt h_value_len_lt h_pair json quoted)
    state
    ()
    ( ( (∀ i : Fin maxKVPairLen, field_vals[i].val < 2 ^ 8) ∧
        (name_index_val + field_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + field_len).val
      ) ∧
      isSubstring.accepts H payloadV payloadHash_val field_vals field_len name_index_val = true ∧
      ( -- (∀ i : Fin maxKVPairLen, (if sb_vals[i] then (1 : ZMod bn254) else 0).val < 2 ^ 8) ∧
        (name_index_val + sb_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
        -- name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
        name_index_val.val < (name_index_val + sb_len).val
      ) ∧
      isSubstring.accepts H (stringBodies_val.map fun b ↦ if b then 1 else 0) payloadHash_val
        (sb_vals.map fun b ↦ if b then 1 else 0)
        sb_len name_index_val
        ∧
      -- (name_index_val + field_len).val < 2 ^ minBits' MAX_JWT_PAYLOAD_LEN ∧
      -- name_index_val.val < MAX_JWT_PAYLOAD_LEN ∧
      -- name_index_val.val < (name_index_val + field_len).val ∧
      (bracketsDepthMap_val.extract name_index_val.val (name_index_val + field_len).val).sum = 0 ∧
      ( --(∀ i : Fin maxKVPairLen, field_vals[i].val < 2^8) ∧
        (∀ i : Fin maxNameLen, name_vals[i].val < 2^8) ∧
        (∀ i : Fin maxValueLen, value_vals[i].val < 2^8) ∧

        (value_index_val - 1).val < maxKVPairLen ∧
        (value_index_val + value_len).val < maxKVPairLen ∧
        0 < (name_len + 2).val ∧ (name_len + 2).val ≤ maxKVPairLen ∧ colon_index_val.val < maxKVPairLen ∧
        0 < (colon_index_val + 1).val ∧ (colon_index_val + 1).val ≤ maxKVPairLen ∧ -- (value_index_val - 1).val < maxKVPairLen ∧
        0 < (value_index_val + value_len + 1).val ∧ (value_index_val + value_len + 1).val ≤ maxKVPairLen ∧ (field_len - 1).val < maxKVPairLen ∧
        1 < maxKVPairLen ∧ 1 < (name_len + 1).val ∧
        value_index_val.val < maxKVPairLen ∧ value_index_val.val < (value_index_val + value_len).val ∧

        parseJWTFieldWithQuotedValue.parses H field_vals field_len name_vals name_len value_vals value_len
          sb_vals
          colon_index_val
          value_index_val
          false
      )
    )
:= by
  intro payloadV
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
  unfold verifyQuotedField
  have hFact1 := assertIsSubstring.convertsM h_H h_pair
    (FString.converts_data h_payload) h_payloadHash h_field_val h_field_len h_ni
    h_len_bound h_n_bn254 hw_minBits
  replace h_payloadHash := converts_skip hFact1 h_payloadHash
  replace h_stringBodies := converts_skip hFact1 h_stringBodies
  replace h_field_val := converts_skip hFact1 h_field_val
  replace h_sb_val := converts_skip hFact1 h_sb_val
  replace h_sb_len := converts_skip hFact1 h_sb_len
  replace h_ni := converts_skip hFact1 h_ni
  replace h_field_len := converts_skip hFact1 h_field_len
  replace h_bracketsDepthMap := converts_skip hFact1 h_bracketsDepthMap
  replace h_name_val := converts_skip hFact1 h_name_val
  replace h_name_len := converts_skip hFact1 h_name_len
  replace h_value_val := converts_skip hFact1 h_value_val
  replace h_value_len := converts_skip hFact1 h_value_len
  replace h_ci := converts_skip hFact1 h_ci
  replace h_vi := converts_skip hFact1 h_vi
  have hFact2 := assertIsSubstring.convertsM h_H h_pair
    (FVec.converts_of_FArray_converts h_stringBodies) h_payloadHash
    (FVec.converts_of_FArray_converts h_sb_val) h_sb_len h_ni
    h_len_bound h_n_bn254 hw_minBits
  replace h_ni := converts_skip hFact2 h_ni
  replace h_field_len := converts_skip hFact2 h_field_len
  replace h_bracketsDepthMap := converts_skip hFact2 h_bracketsDepthMap
  replace h_field_val := converts_skip hFact2 h_field_val
  replace h_sb_val := converts_skip hFact2 h_sb_val
  replace h_name_val := converts_skip hFact2 h_name_val
  replace h_name_len := converts_skip hFact2 h_name_len
  replace h_value_val := converts_skip hFact2 h_value_val
  replace h_value_len := converts_skip hFact2 h_value_len
  replace h_ci := converts_skip hFact2 h_ci
  replace h_vi := converts_skip hFact2 h_vi
  have hFact3 := enforceNotNested.convertsM h_ni h_field_len h_bracketsDepthMap
    h_n_bn254 hw_minBits
  replace h_field_val := converts_skip hFact3 h_field_val
  replace h_sb_val := converts_skip hFact3 h_sb_val
  replace h_field_len := converts_skip hFact3 h_field_len
  replace h_name_val := converts_skip hFact3 h_name_val
  replace h_name_len := converts_skip hFact3 h_name_len
  replace h_value_val := converts_skip hFact3 h_value_val
  replace h_value_len := converts_skip hFact3 h_value_len
  replace h_ci := converts_skip hFact3 h_ci
  replace h_vi := converts_skip hFact3 h_vi
  have hOfBool := FB.ofBool.convertsM (p := bn254) (b := false)
    (state := (enforceNotNested quoted.nameIndex quoted.field.len json.bracketsDepthMap).getState
      ((assertIsSubstring h_pair json.stringBodies.data json.payloadHash quoted.fieldStringBodies
          quoted.nameIndex).getState
        ((assertIsSubstring h_pair json.payload.data json.payloadHash quoted.field
            quoted.nameIndex).getState state)))
  replace h_field_val := converts_skip hOfBool h_field_val
  replace h_sb_val := converts_skip hOfBool h_sb_val
  replace h_field_len := converts_skip hOfBool h_field_len
  replace h_name_val := converts_skip hOfBool h_name_val
  replace h_name_len := converts_skip hOfBool h_name_len
  replace h_value_val := converts_skip hOfBool h_value_val
  replace h_value_len := converts_skip hOfBool h_value_len
  replace h_ci := converts_skip hOfBool h_ci
  replace h_vi := converts_skip hOfBool h_vi
  have hFact4 := parseJWTFieldWithQuotedValue.convertsM h_H h_name_len_lt h_value_len_lt
    h_field_val h_sb_val h_field_len h_name_val h_name_len h_value_val h_value_len
    h_ci h_vi hOfBool.result h_name_len_w h_colon_index_w h_value_index_w h_field_len_w
    h_sum_len_w h_len_bound
  have hFact4' := convertsM_of_convertsM hFact4 rfl ⟨fun h _ ↦ h, fun h ↦ h trivial⟩
  have hStep4 := convertsM_bind hOfBool hFact4' (fun _ ↦ trivial)
  have hWhole := bind_convertsM hFact1 hFact2 hFact3 hStep4
  -- `parseJWTFieldWithQuotedValue.convertsM`'s own conclusion states
  -- `(value_index_val - 1).val < maxKVPairLen` twice (once standalone, once just before the
  -- `0 < (value_index_val + value_len + 1).val` block); the public-facing goal above drops the
  -- second occurrence (and the leading field-byte-range conjunct, redundant with `hA1`'s own).
  refine convertsM_of_convertsM hWhole rfl ?_
  constructor
  · rintro ⟨⟨hA1, haccepts1⟩, ⟨⟨-, hA2b1, -, hA2b2⟩, haccepts2⟩,
      ⟨-, -, -, hsum0⟩,
      -, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12, h13, h14, h15, h16, h17, h18, h19⟩
    obtain ⟨hAbyte, hA1b1, hA1MAX, hA1b2⟩ := hA1
    exact ⟨⟨hAbyte, hA1b1, hA1MAX, hA1b2⟩, haccepts1, ⟨hA2b1, hA2b2⟩, haccepts2, hsum0,
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
  · rintro ⟨hA1, haccepts1, ⟨hA2b1, hA2b2⟩, haccepts2, hsum0,
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
    obtain ⟨hAbyte, hA1b1, hA1MAX, hA1b2⟩ := hA1
    have hByteSb : ∀ i : Fin maxKVPairLen,
        (sb_vals.map fun (b : Bool) ↦ if b then (1 : ZMod bn254) else 0)[i].val < 2 ^ 8 := by
      intro i
      simp only [Fin.getElem_fin, Vector.getElem_map]
      exact hb8 sb_vals[i]
    exact ⟨⟨⟨hAbyte, hA1b1, hA1MAX, hA1b2⟩, haccepts1⟩,
      ⟨⟨hByteSb, hA2b1, hA1MAX, hA2b2⟩, haccepts2⟩,
      ⟨hA1b1, hA1MAX, hA1b2, hsum0⟩,
      ⟨hAbyte, h2, h3, h4, h5, h6, h7, h8, h9, h10, h4, h12, h13, h14, h15, h16, h17, h18, h19⟩⟩

theorem sound
  {payloadLen fieldLen nameLen valueLen nameIndex : ℕ}
  {payload field name value : String}
  {stringBodies fieldStringBodies : Array Bool}
  {colonIndex valueIndex : ZMod bn254}
  {payloadHash : ZMod bn254}
  (h_payload_len : payload.length ≤ payloadLen)
  (h_field_len : field.length ≤ fieldLen)
  (h_name_len : name.length ≤ nameLen)
  (h_value_len : value.length ≤ valueLen)
  (h_field_nonempty : 0 < field.length)
  (h_name_nonempty : 0 < name.length)
  (h_value_nonempty : 0 < value.length)
  (h_nameIndex : nameIndex < payloadLen)
  (h_name_pos : 1 < fieldLen)
  (h_value_pos : valueIndex.val < fieldLen)
  (h_sum : payloadLen + fieldLen < bn254)
  (h_sum_name : fieldLen + nameLen < bn254)
  (h_sum_value : fieldLen + valueLen < bn254)
  (hc₁ : ∀ c ∈ payload.toList, c.toNat < 256)
  (hc₂ : ∀ c ∈ field.toList, 0 < c.toNat ∧ c.toNat < 256)
  (hc₃ : ∀ c ∈ name.toList, 0 < c.toNat ∧ c.toNat < 256)
  (hc₄ : ∀ c ∈ value.toList, 0 < c.toNat ∧ c.toNat < 256)
  (h_sb : stringBodies.size = payload.length)
  (h_fsb : fieldStringBodies.size = field.length)
  (h_bad :
    -- For the first `isSubstring.accepts`
    ¬ nameIndex + field.length ≤ payload.length ∨
    ¬ field.toList <+: payload.toList.drop nameIndex ∨
    -- For the second `isSubstring.accepts`
    ¬ nameIndex + fieldStringBodies.size ≤ stringBodies.size ∨
    ¬ fieldStringBodies.toList <+: stringBodies.toList.drop nameIndex ∨
    -- For `parseJWTFieldWithQuotedValue.parses`
    ¬ (1 + name.length ≤ field.length ∧ name.toList <+: field.toList.drop 1) ∨
    ¬ (valueIndex.val + value.length ≤ field.length ∧
        value.toList <+: field.toList.drop valueIndex.val
      )
  ) :
  randomOracle.toOuterMeasure
    {f |
      isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
        (encodeV fieldLen field)
        field.length
        nameIndex
        ∧
      isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies) payloadHash
        (PaddedBitVector.encodeV fieldLen fieldStringBodies)
        fieldStringBodies.size
        nameIndex
        ∧
      parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
        (encodeV fieldLen field)
        field.length
        (encodeV nameLen name)
        name.length
        (encodeV valueLen value)
        value.length
        (PaddedBitVector.padBoolV fieldLen fieldStringBodies)
        colonIndex
        valueIndex
        false
    } ≤
      ( (max
          (payloadLen - 1 + (fieldLen - 1) + 25)
          (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
            : ℕ
        ) : ENNReal
      ) / bn254
:= by
  rcases h_bad with h1 | h2 | h3 | h4 | h5 | h6
  · -- Disjunct 1: payload/field fit fails.
    have h_sub :
        {f |
          isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex ∧
          isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
            payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
            fieldStringBodies.size nameIndex ∧
          parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
            (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
            (encodeV valueLen value) value.length
            (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
        {f | isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
              (encodeV fieldLen field) field.length nameIndex = true} :=
      fun f hf => hf.1
    refine (MeasureTheory.measure_mono h_sub).trans ?_
    refine (isSubstring.sound (n := payloadLen) (m := fieldLen) (s := nameIndex) payloadHash
      h_payload_len h_field_len h_field_nonempty h_nameIndex h_sum hc₁ hc₂
      (not_and_or.mpr (Or.inl h1))).trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast
      (show payloadLen - 1 + (fieldLen - 1) + 25 ≤
          max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
        by omega)
  · -- Disjunct 2: payload/field prefix fails.
    have h_sub :
        {f |
          isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex ∧
          isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
            payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
            fieldStringBodies.size nameIndex ∧
          parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
            (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
            (encodeV valueLen value) value.length
            (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
        {f | isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
              (encodeV fieldLen field) field.length nameIndex = true} :=
      fun f hf => hf.1
    refine (MeasureTheory.measure_mono h_sub).trans ?_
    refine (isSubstring.sound (n := payloadLen) (m := fieldLen) (s := nameIndex) payloadHash
      h_payload_len h_field_len h_field_nonempty h_nameIndex h_sum hc₁ hc₂
      (not_and_or.mpr (Or.inr h2))).trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast
      (show payloadLen - 1 + (fieldLen - 1) + 25 ≤
          max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
        by omega)
  · -- Disjunct 3: stringBodies/fieldStringBodies fit fails. `h_sb`/`h_fsb` identify its fit
    -- condition with disjunct 1's verbatim, so the same bound on the *first* `accepts` applies
    -- (Pr[A ∧ B ∧ C] ≤ Pr[A]).
    have h1' : ¬ nameIndex + field.length ≤ payload.length := by omega
    have h_sub :
        {f |
          isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex ∧
          isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
            payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
            fieldStringBodies.size nameIndex ∧
          parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
            (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
            (encodeV valueLen value) value.length
            (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
        {f | isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
              (encodeV fieldLen field) field.length nameIndex = true} :=
      fun f hf => hf.1
    refine (MeasureTheory.measure_mono h_sub).trans ?_
    refine (isSubstring.sound (n := payloadLen) (m := fieldLen) (s := nameIndex) payloadHash
      h_payload_len h_field_len h_field_nonempty h_nameIndex h_sum hc₁ hc₂
      (not_and_or.mpr (Or.inl h1'))).trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast
      (show payloadLen - 1 + (fieldLen - 1) + 25 ≤
          max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
        by omega)
  · -- Disjunct 4: stringBodies/fieldStringBodies prefix fails. Split on whether the window fits:
    -- if it doesn't, this is (via `h_sb`/`h_fsb`) disjunct 1's fit failure again; if it does,
    -- `substrAt_boolArray_iff_of_fit` turns the failed prefix into a failed `SubstrAt`, and
    -- `prob_accepts_le` bounds the *second* `accepts` directly — no hashed-string doubling, since
    -- `payloadHash` here is a free value, not self-hashed.
    by_cases h_fit : nameIndex + fieldStringBodies.size ≤ stringBodies.size
    · have h_sub :
          {f |
            isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
              (encodeV fieldLen field) field.length nameIndex ∧
            isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
              payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
              fieldStringBodies.size nameIndex ∧
            parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
              (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
              (encodeV valueLen value) value.length
              (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
          {f | isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
                payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
                fieldStringBodies.size nameIndex = true} :=
        fun f hf => hf.2.1
      refine (MeasureTheory.measure_mono h_sub).trans ?_
      have h_fsb0 : 0 < fieldStringBodies.size := by omega
      have h_fsb_len : fieldStringBodies.size ≤ fieldLen := by omega
      have h_sb_len : stringBodies.size ≤ payloadLen := by omega
      have h_s : (nameIndex : ZMod bn254).val = nameIndex := ZMod.val_natCast_of_lt (by omega)
      have h_l : (fieldStringBodies.size : ZMod bn254).val = fieldStringBodies.size :=
        ZMod.val_natCast_of_lt (by omega)
      have h_e : ((nameIndex : ZMod bn254) + (fieldStringBodies.size : ZMod bn254)).val
          = nameIndex + fieldStringBodies.size := by
        rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
      have h_not_sub :
          ¬ isSubstring.SubstrAt (PaddedBitVector.encodeV (p := bn254) payloadLen stringBodies)
            (PaddedBitVector.encodeV (p := bn254) fieldLen fieldStringBodies) nameIndex
            fieldStringBodies.size := by
        rw [isSubstring.substrAt_boolArray_iff_of_fit (p := bn254) (by decide) h_fit h_fsb0
          h_sb_len h_fsb_len]
        exact h4
      refine (isSubstring.prob_accepts_le (PaddedBitVector.encodeV (p := bn254) payloadLen stringBodies)
        payloadHash (PaddedBitVector.encodeV (p := bn254) fieldLen fieldStringBodies)
        (fieldStringBodies.size : ZMod bn254) (nameIndex : ZMod bn254) (by rwa [h_s])
        (by rw [h_s, h_e]; omega) (by rw [h_s, h_l]; exact h_not_sub)).trans
        (ENNReal.div_le_div_right ?_ _)
      exact_mod_cast
        (show payloadLen - 1 + (fieldLen - 1) + 25 ≤
            max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
          by omega)
    · have h_fit' : ¬ nameIndex + field.length ≤ payload.length := by omega
      have h_sub :
          {f |
            isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
              (encodeV fieldLen field) field.length nameIndex ∧
            isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
              payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
              fieldStringBodies.size nameIndex ∧
            parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
              (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
              (encodeV valueLen value) value.length
              (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
          {f | isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
                (encodeV fieldLen field) field.length nameIndex = true} :=
        fun f hf => hf.1
      refine (MeasureTheory.measure_mono h_sub).trans ?_
      refine (isSubstring.sound (n := payloadLen) (m := fieldLen) (s := nameIndex) payloadHash
        h_payload_len h_field_len h_field_nonempty h_nameIndex h_sum hc₁ hc₂
        (not_and_or.mpr (Or.inl h_fit'))).trans (ENNReal.div_le_div_right ?_ _)
      exact_mod_cast
        (show payloadLen - 1 + (fieldLen - 1) + 25 ≤
            max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
          by omega)
  · -- Disjunct 5: `name` is not really a substring of `field`.
    have h_sub :
        {f |
          isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex ∧
          isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
            payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
            fieldStringBodies.size nameIndex ∧
          parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
            (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
            (encodeV valueLen value) value.length
            (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
        {f | parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
              (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
              (encodeV valueLen value) value.length
              (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} :=
      fun f hf => hf.2.2
    refine (MeasureTheory.measure_mono h_sub).trans ?_
    refine (parseJWTFieldWithQuotedValue.sound field name value
      (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex
      h_field_len h_name_len h_value_len h_name_nonempty h_value_nonempty h_name_pos h_value_pos
      h_sum_name h_sum_value (fun c hc => (hc₂ c hc).2) hc₃ hc₄
      (Or.inl h5)).trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast
      (show fieldLen - 1 + (max nameLen valueLen - 1) + 50 ≤
          max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
        by omega)
  · -- Disjunct 6: `value` is not really a substring of `field`.
    have h_sub :
        {f |
          isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex ∧
          isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
            payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies)
            fieldStringBodies.size nameIndex ∧
          parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
            (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
            (encodeV valueLen value) value.length
            (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} ⊆
        {f | parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
              (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
              (encodeV valueLen value) value.length
              (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false} :=
      fun f hf => hf.2.2
    refine (MeasureTheory.measure_mono h_sub).trans ?_
    refine (parseJWTFieldWithQuotedValue.sound field name value
      (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex
      h_field_len h_name_len h_value_len h_name_nonempty h_value_nonempty h_name_pos h_value_pos
      h_sum_name h_sum_value (fun c hc => (hc₂ c hc).2) hc₃ hc₄
      (Or.inr h6)).trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast
      (show fieldLen - 1 + (max nameLen valueLen - 1) + 50 ≤
          max (payloadLen - 1 + (fieldLen - 1) + 25) (fieldLen - 1 + (max nameLen valueLen - 1) + 50)
        by omega)

theorem complete
  {payloadLen fieldLen nameLen valueLen nameIndex : ℕ}
  {payload field name value : String}
  {stringBodies fieldStringBodies : Array Bool}
  {colonIndex valueIndex : ZMod bn254}
  {payloadHash : ZMod bn254}
  (h_payload_len : payload.length ≤ payloadLen)
  (h_field_len : field.length ≤ fieldLen)
  (h_name_len : name.length ≤ nameLen)
  (h_value_len : value.length ≤ valueLen)
  (h_field_nonempty : 0 < field.length)
  (h_name_nonempty : 0 < name.length)
  (h_value_nonempty : 0 < value.length)
  -- (h_nameIndex : nameIndex < payloadLen)
  -- (h_name_pos : 1 < fieldLen)
  -- (h_value_pos : valueIndex.val < fieldLen)
  (h_sum : payloadLen + fieldLen < bn254)
  (h_sum_name : fieldLen + nameLen < bn254)
  (h_sum_value : fieldLen + valueLen < bn254)
  (hc₁ : ∀ c ∈ payload.toList, c.toNat < 256)
  (hc₂ : ∀ c ∈ field.toList, 0 < c.toNat ∧ c.toNat < 256)
  (hc₃ : ∀ c ∈ name.toList, 0 < c.toNat ∧ c.toNat < 256)
  (hc₄ : ∀ c ∈ value.toList, 0 < c.toNat ∧ c.toNat < 256)
  (h_sb : stringBodies.size = payload.length)
  (h_fsb : fieldStringBodies.size = field.length)
  -- For the first `isSubstring.accepts`
  (h_fit₁ : nameIndex + field.length ≤ payload.length)
  (h_pre₁ : field.toList <+: payload.toList.drop nameIndex)
    -- For the second `isSubstring.accepts`
  (h_fit₂ : nameIndex + fieldStringBodies.size ≤ stringBodies.size)
  (h_pre₂ : fieldStringBodies.toList <+: stringBodies.toList.drop nameIndex)
  -- For `parseJWTFieldWithQuotedValue.parses`
  (h_fit_name : 1 + name.length ≤ field.length)
  (h_pre_name : name.toList <+: field.toList.drop 1)
  (h_fit_val : valueIndex.val + value.length ≤ field.length)
  (h_pre_val : value.toList <+: field.toList.drop valueIndex.val)
  (h_colon_order : name.length < colonIndex.val)
  (h_value_order : colonIndex.val < valueIndex.val)
  (h_open_quote : field.toList[0]? = some '\"')
  (h_close_quote : field.toList[name.length + 1]? = some '\"')
  (h_quoted₁ : field.toList[(valueIndex - 1).val]? = some '\"')
  (h_quoted₂ : field.toList[(valueIndex + value.length).val]? = some '\"')
  (h_colon : field.toList[colonIndex.val]? = some ':')
  (h_last_char : field.toList[field.length - 1]? = some ',' ∨
    field.toList[field.length - 1]? = some '}')
  (h_ws_zones : ∀ i,
    name.length + 2 ≤ i ∧ i < colonIndex.val ∨
    colonIndex.val + 1 ≤ i ∧ i < (valueIndex - 1).val ∨
    valueIndex.val + value.length + 1 ≤ i ∧ i < field.length - 1 →
    (field.toList[i]?.elim false (isWs ∘ Char.toNat) : Prop)
  )
  (h_stringBodies : ∀ i : ℕ,
    1 ≤ i ∧ i < name.length + 1 ∨
    valueIndex.val ≤ i ∧ i < valueIndex.val + value.length ↔
      fieldStringBodies.toList[i]? = some true
  )
  :
  randomOracle.toOuterMeasure
    {f |
      ¬ isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
        (encodeV fieldLen field)
        field.length
        nameIndex
        ∨
      ¬ isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies) payloadHash
        (PaddedBitVector.encodeV fieldLen fieldStringBodies)
        fieldStringBodies.size
        nameIndex
        ∨
      ¬ parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
        (encodeV fieldLen field)
        field.length
        (encodeV nameLen name)
        name.length
        (encodeV valueLen value)
        value.length
        (PaddedBitVector.padBoolV fieldLen fieldStringBodies)
        colonIndex
        valueIndex
        false
    } ≤
      ( (payloadLen - 1 + 25) + (payloadLen - 1 + 25) + (2 * (fieldLen - 1) + 100 : ℕ) : ENNReal
      ) / bn254
:= by
  have hA : randomOracle.toOuterMeasure
      {f | ¬ isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
        (encodeV fieldLen field) field.length nameIndex} ≤
      (((payloadLen - 1) + 25 : ℕ) : ENNReal) / bn254 := by
    have h := isSubstring.complete (n := payloadLen) (m := fieldLen) (s := nameIndex) payloadHash
      h_payload_len h_field_len h_field_nonempty h_sum hc₁ hc₂ h_fit₁ h_pre₁
    simpa only [Bool.not_eq_true] using h
  have hB : randomOracle.toOuterMeasure
      {f | ¬ isSubstring.accepts (Query.toHashFn f) (PaddedBitVector.encodeV payloadLen stringBodies)
        payloadHash (PaddedBitVector.encodeV fieldLen fieldStringBodies) fieldStringBodies.size
        nameIndex} ≤
      (((payloadLen - 1) + 25 : ℕ) : ENNReal) / bn254 := by
    have hFsb0 : 0 < fieldStringBodies.size := by omega
    have hFsb2 : 1 < fieldStringBodies.size := by omega
    have hFsbLen : fieldStringBodies.size ≤ fieldLen := by omega
    have hSbLen : stringBodies.size ≤ payloadLen := by omega
    have hNameIdxBn : nameIndex < bn254 := by omega
    have hFsbSizeBn : fieldStringBodies.size < bn254 := by omega
    have hSumBn : nameIndex + fieldStringBodies.size < bn254 := by omega
    have h_s : (nameIndex : ZMod bn254).val = nameIndex := ZMod.val_natCast_of_lt hNameIdxBn
    have h_l : (fieldStringBodies.size : ZMod bn254).val = fieldStringBodies.size :=
      ZMod.val_natCast_of_lt hFsbSizeBn
    have h_e : ((nameIndex : ZMod bn254) + (fieldStringBodies.size : ZMod bn254)).val
        = nameIndex + fieldStringBodies.size := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt hSumBn]
    have h_sub : isSubstring.SubstrAt (PaddedBitVector.encodeV (p := bn254) payloadLen stringBodies)
        (PaddedBitVector.encodeV (p := bn254) fieldLen fieldStringBodies) nameIndex
        fieldStringBodies.size :=
      (isSubstring.substrAt_boolArray_iff_of_fit (p := bn254) (by decide) h_fit₂ hFsb0 hSbLen
        hFsbLen).mpr h_pre₂
    have h_sub' : isSubstring.SubstrAt (PaddedBitVector.encodeV (p := bn254) payloadLen stringBodies)
        (PaddedBitVector.encodeV (p := bn254) fieldLen fieldStringBodies)
        (nameIndex : ZMod bn254).val (fieldStringBodies.size : ZMod bn254).val := by
      rw [h_s, h_l]; exact h_sub
    have h := isSubstring.prob_rejects_le
      (PaddedBitVector.encodeV (p := bn254) payloadLen stringBodies) payloadHash
      (PaddedBitVector.encodeV (p := bn254) fieldLen fieldStringBodies)
      (fieldStringBodies.size : ZMod bn254) (nameIndex : ZMod bn254)
      (by rw [h_s]; omega) (by rw [h_s, h_e]; omega) h_sub' (by
        rw [h_s, h_e]
        intro h0
        have h_coeff := congrArg (fun P ↦ Polynomial.coeff P (nameIndex + 1)) h0
        simp only [FiatShamir.coeff_vecPoly, Polynomial.coeff_zero,
          isSubstring.ext_window _ (show nameIndex ≤ nameIndex + fieldStringBodies.size by omega)]
          at h_coeff
        rw [if_pos (⟨by omega, by omega⟩ :
          nameIndex ≤ nameIndex + 1 ∧ nameIndex + 1 < nameIndex + fieldStringBodies.size)]
          at h_coeff
        have h_at := h_sub (nameIndex + 1)
        simp only [show nameIndex ≤ nameIndex + 1 by omega,
          show nameIndex + 1 < nameIndex + fieldStringBodies.size by omega, and_self, if_true,
          show nameIndex + 1 - nameIndex = 1 by omega] at h_at
        rw [h_at] at h_coeff
        have h1lt : 1 < fieldStringBodies.toList.length := by rw [Array.length_toList]; omega
        have hv1 : fieldStringBodies.toList[1]'h1lt = true := by
          have hmem := (h_stringBodies 1).mp (Or.inl ⟨le_refl 1, by omega⟩)
          have hget := List.getElem?_eq_getElem h1lt
          rw [hmem] at hget
          exact Option.some.inj hget.symm
        rw [isSubstring.ext_encodeV_bool hFsbLen, dif_pos h1lt, hv1] at h_coeff
        simp at h_coeff)
    simpa only [Bool.not_eq_true] using h
  have hC := parseJWTFieldWithQuotedValue.complete field name value colonIndex valueIndex
    (PaddedBitVector.padBoolV fieldLen fieldStringBodies)
    h_field_len h_name_len h_value_len h_name_nonempty h_value_nonempty
    (by omega) h_sum_name h_sum_value
    (fun c hc => (hc₂ c hc).2) hc₃ hc₄
    h_fit_name h_pre_name h_fit_val h_pre_val
    h_colon_order h_value_order h_open_quote h_close_quote h_quoted₁ h_quoted₂ h_colon h_last_char
    h_ws_zones
    (fun i ↦ (h_stringBodies i).trans (by
      have hFsbLen' : fieldStringBodies.size ≤ fieldLen := by omega
      by_cases hiLt : i < fieldStringBodies.size
      · have hiw : i < fieldLen := by omega
        have hiL : i < fieldStringBodies.toList.length := by rw [Array.length_toList]; exact hiLt
        rw [List.getElem?_eq_getElem hiL, Vector.getElem?_toList, Vector.getElem?_eq_getElem hiw]
        simp [PaddedBitVector.padBoolV, Vector.getElem_ofFn, dif_pos hiLt, Array.getElem_toList]
      · have h_none : fieldStringBodies.toList[i]? = none :=
          List.getElem?_eq_none (by rw [Array.length_toList]; omega)
        rw [h_none]
        by_cases hiLt' : i < fieldLen
        · rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem hiLt']
          simp [PaddedBitVector.padBoolV, Vector.getElem_ofFn, dif_neg hiLt]
        · have h_none' : (PaddedBitVector.padBoolV fieldLen fieldStringBodies).toList[i]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [h_none']))
  rw [Set.setOf_or, Set.setOf_or]
  calc randomOracle.toOuterMeasure
        ({f | ¬ isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex} ∪
          ({f | ¬ isSubstring.accepts (Query.toHashFn f)
              (PaddedBitVector.encodeV payloadLen stringBodies) payloadHash
              (PaddedBitVector.encodeV fieldLen fieldStringBodies) fieldStringBodies.size
              nameIndex} ∪
            {f | ¬ parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
              (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
              (encodeV valueLen value) value.length
              (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false}))
      ≤ randomOracle.toOuterMeasure
          {f | ¬ isSubstring.accepts (Query.toHashFn f) (encodeV payloadLen payload) payloadHash
            (encodeV fieldLen field) field.length nameIndex} +
        randomOracle.toOuterMeasure
          ({f | ¬ isSubstring.accepts (Query.toHashFn f)
              (PaddedBitVector.encodeV payloadLen stringBodies) payloadHash
              (PaddedBitVector.encodeV fieldLen fieldStringBodies) fieldStringBodies.size
              nameIndex} ∪
            {f | ¬ parseJWTFieldWithQuotedValue.parses (Query.toHashFn f)
              (encodeV fieldLen field) field.length (encodeV nameLen name) name.length
              (encodeV valueLen value) value.length
              (PaddedBitVector.padBoolV fieldLen fieldStringBodies) colonIndex valueIndex false}) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ (((payloadLen - 1) + 25 : ℕ) : ENNReal) / bn254 +
        ((((payloadLen - 1) + 25 : ℕ) : ENNReal) / bn254 +
          ((2 * (fieldLen - 1) + 100 : ℕ) : ENNReal) / bn254) :=
        add_le_add hA (MeasureTheory.measure_union_le _ _ |>.trans (add_le_add hB hC))
    _ = ( (payloadLen - 1 + 25) + (payloadLen - 1 + 25) + (2 * (fieldLen - 1) + 100 : ℕ) : ENNReal)
        / bn254 := by
        rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
        norm_cast
        congr 1
        norm_cast
        omega

end verifyQuotedField
