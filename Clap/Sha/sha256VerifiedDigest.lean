import Clap.Lang.Poseidon.Computes
import Clap.RandomOracle.HashFn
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
  (sha2NumBytes : Vector (F bn254) SHA2_NUM_BITS_LEN)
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
  let paddingStartBits ← paddingStart * (← mkF 8)
  let diff1 ← blockBits - paddingStartBits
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
  sha2Padding.tail.foldlM (fun _ x ↦ do assert_eq x (← mkF 0)) ()

  -- RFC 4634 §4.1.c: The 8-byte big-endian length encoding appears immediately
  -- after the zero-padded bytes.
  -- CIRCOM (PaddingVerify.circom):
  --   AssertIsSubstring(MAX_INPUT_LEN, 8)(in, in_hash, L_byte_encoded, 8, padding_start+(K+1)/8);
  let eightLen ← mkF 8
  let numBitsFStr : FString bn254 SHA2_NUM_BITS_LEN := ⟨sha2NumBytes, eightLen⟩
  let paddingPlusLen ← paddingStart + KPlus1Div8
  assertIsSubstring (by decide) data.data dataHash numBitsFStr paddingPlusLen

  -- RFC 4634 §4.1.c: The decoded length must equal 8 * paddingStart (message length in bits).
  -- CIRCOM (PaddingVerify.circom):
  --   signal L_bits[64] <== Bytes2BigEndianBits(8)(L_byte_encoded);
  --   signal L_decoded <== BigEndianBits2Num(64)(L_bits);
  --   L_decoded === 8*padding_start;
  let lBits ← Packing.bytes2BigEndianBits sha2NumBytes
  let lDecoded ← Packing.bigEndianBits2Num lBits
  let eight ← mkF 8
  let rhs ← eight * paddingStart
  assert_eq lDecoded rhs

def sha256VerifiedDigest
  (data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN)
  (paddingStart : F bn254)
  (sha2NumBlocks : F bn254)
  (sha2NumBytes : (FVec bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : (FVec bn254) SHA2_PADDING_LEN) :
  ClapM bn254 ((FVec bn254) 4)
:= do
  sha256VerifyPadding data paddingStart sha2NumBlocks sha2NumBytes sha2Padding
  sorry

namespace sha256VerifyPadding

open Clap Lang FString FArray Primes Poseidon RandomOracle

private instance instFact2LtBn254 : Fact (2 < Primes.bn254) := ⟨by decide⟩

/-- `(num2bitsLsbPureV n f).toList` and `num2bitsLsbPure n f` are the same LSB-first bit list,
by the same recursion; neither file states the bridge. -/
private lemma numList_eq (n : ℕ) (f : ZMod Primes.bn254) :
    (Clap.num2bitsLsbPureV n f).toList = Clap.num2bitsLsbPure n f := by
  induction n generalizing f with
  | zero => simp [Clap.num2bitsLsbPureV, Clap.num2bitsLsbPureV.aux, Clap.num2bitsLsbPure]
  | succ n ih =>
    rw [Clap.num2bitsLsbPureV_succ, Clap.num2bitsLsbPure, ih]

/-- A `foldr` with carry `+ 2*acc` reduces to `bits2num` plus the carry shifted past the whole
list -- the model-agnostic identity behind "decompose then recompose with a running prefix". -/
private lemma foldr_carry_eq (l : List (ZMod Primes.bn254)) (acc : ZMod Primes.bn254) :
    l.foldr (fun x acc' => x + 2 * acc') acc = Clap.bits2num l + 2 ^ l.length * acc := by
  induction l with
  | nil => simp [Clap.bits2num]
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    rw [ih]
    unfold Clap.bits2num
    simp only [List.foldr_cons]
    ring

private lemma bits_zero_or_one (n : ℕ) (f : ZMod Primes.bn254) :
    ∀ x ∈ Clap.num2bitsLsbPure n f, x = 0 ∨ x = 1 := by
  intro x hx
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hx
  have := Clap.num2bitsLsbPure_bits (p := Primes.bn254) (w := n) (v := f)
    ⟨i, by rwa [Clap.num2bitsLsbPure_length] at hi⟩
  simpa [heq] using this

private lemma foldr_congr_of_mem {α β : Type} (f g : α → β → β) (l : List α) (acc : β)
    (h : ∀ x ∈ l, ∀ y, f x y = g x y) : l.foldr f acc = l.foldr g acc := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [h x List.mem_cons_self, ih (fun y hy z => h y (List.mem_cons_of_mem x hy) z)]

private lemma foldl_congr_of_mem {α β : Type} (f g : β → α → β) (l : List α) :
    ∀ acc, (∀ x ∈ l, ∀ y, f y x = g y x) → l.foldl f acc = l.foldl g acc := by
  induction l with
  | nil => intro acc h; rfl
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self acc]
    exact ih _ (fun y hy z => h y (List.mem_cons_of_mem x hy) z)

/-- One byte's big-endian bit chunk, folded with carry `acc`, shifts `acc` left 8 bits and adds
the byte -- given the byte is actually in range, so its bit decomposition is exact. -/
private lemma byteChunk_eq (b : ZMod Primes.bn254) (hb : b.val < 2 ^ 8) (acc : ZMod Primes.bn254) :
    (((Clap.num2bitsLsbPureV 8 b).map (· == 1)).reverse.toList).foldl
      (fun acc' (bit : Bool) ↦ (if bit then (1 : ZMod Primes.bn254) else 0) + 2 * acc') acc
    = acc * 2 ^ 8 + b := by
  rw [Vector.toList_reverse, Vector.toList_map, List.foldl_reverse, List.foldr_map]
  rw [foldr_congr_of_mem
        (f := fun x acc' => (if (x == 1 : Bool) then (1 : ZMod Primes.bn254) else 0) + 2 * acc')
        (g := fun x acc' => x + 2 * acc')]
  · rw [foldr_carry_eq, numList_eq, Clap.bits2num_of_num2bitsLsbPure_eq hb,
        Clap.num2bitsLsbPure_length]
    ring
  · intro x hx y
    rw [numList_eq] at hx
    rcases bits_zero_or_one 8 b x hx with h | h <;> simp [h]

/-- The bridge the length check needs: `Packing.bigEndianBits2Num ∘ Packing.bytes2BigEndianBits`
reconstructs exactly the Horner (big-endian) reading of the bytes, given every byte is in range.
No such identity exists elsewhere in the repo (`bytes2BigEndianBits`/`bigEndianBits2Num` only ever
compose through `assertIsConcatenation`-style gadgets, never against a plain `foldl`). -/
private lemma bigEndianBytes_eq_horner {n : ℕ} (bytes : Vector (ZMod Primes.bn254) n)
    (h : ∀ i : Fin n, bytes[i].val < 2 ^ 8) :
  FArray.toNum
    ((bytes.map fun b ↦ ((Clap.num2bitsLsbPureV 8 b).map (· == 1)).reverse).flatten).reverse
  = bytes.foldl (fun acc b ↦ acc * 2 ^ 8 + b) 0
:= by
  unfold FArray.toNum
  rw [Vector.reverse_reverse, Vector.foldl_flatten, Vector.foldl_map]
  rw [← Vector.foldl_toList, ← Vector.foldl_toList (f := fun acc b ↦ acc * 2 ^ 8 + b)]
  apply foldl_congr_of_mem
  intro x hx acc
  rw [← Vector.foldl_toList]
  apply byteChunk_eq
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < n := by rwa [Vector.length_toList] at hi
  have := h ⟨i, hi'⟩
  rw [← heq]
  simpa using this

private lemma getElemBang_of_converts
  {k : ℕ} {state : ClapMState bn254} {v : FVec bn254 k} {v_val : Vector (ZMod bn254) k}
  (h : Converts FVec.conversion state v v_val) (idx : ℕ) (h_idx : idx < k) :
  Converts F.conversion state v[idx]! v_val[idx]
:= by
  simp only [getElem!_pos v idx h_idx]
  exact FVec.converts_getElem h h_idx

def sha256VerifyPaddingSpec {H : HashFn}
  (data : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN)
  (paddingStart : ZMod bn254)
  (sha2NumBlocks : ZMod bn254)
  (sha2NumBytes : Vector (ZMod bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : Vector (ZMod bn254) SHA2_PADDING_LEN) :
  Prop
:=
  let blockBits := sha2NumBlocks * 512
  let paddingStartBits := paddingStart * 8
  let K := blockBits - paddingStartBits - 1 - 64
  let paddedLen := sha2NumBlocks * 64
  let hash := hashBytesToFieldSpec H data paddedLen
  let kPlus1Div8Val := K.val.succ / 8
  let paddingPlusLen := paddingStart + kPlus1Div8Val
  let sha2Num : ZMod bn254 :=
    sha2NumBytes.foldl (b := 0) fun acc byte ↦ acc * 2^8 + byte
  (∀ i : Fin MAX_B64U_JWT_NO_SIG_LEN, data[i].val < 2^8) ∧
  (∀ i : Fin SHA2_PADDING_LEN, sha2Padding[i].val < 2^8) ∧
  (∀ i : Fin SHA2_NUM_BITS_LEN, sha2NumBytes[i].val < 2^8) ∧
  K.val < 2^9 ∧ K.val % 8 = 7 ∧
  sha2Padding[0] = 128 ∧
  (∀ i : Fin 63, sha2Padding[i.succ] = 0) ∧
  sha2Num = 8 * paddingStart ∧
  -- For the first substring check
  paddingPlusLen.val < 2 ^ minBits' MAX_B64U_JWT_NO_SIG_LEN ∧
  paddingStart.val < MAX_B64U_JWT_NO_SIG_LEN ∧
  paddingStart.val < paddingPlusLen.val ∧
  isSubstring.accepts H data hash sha2Padding kPlus1Div8Val paddingStart ∧
  -- For the second substring check
  (paddingPlusLen + 8).val < 2 ^ minBits' MAX_B64U_JWT_NO_SIG_LEN ∧
  paddingPlusLen.val < MAX_B64U_JWT_NO_SIG_LEN ∧
  paddingPlusLen.val < (paddingPlusLen + 8).val ∧
  isSubstring.accepts H data hash sha2NumBytes 8 paddingPlusLen

lemma convertsM {H : HashFn} (h_H : Computes H)
  {state}
  {data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN}
  {paddingStart : F bn254}
  {sha2NumBlocks : F bn254}
  {sha2NumBytes : FVec bn254 SHA2_NUM_BITS_LEN}
  {sha2Padding : FVec bn254 SHA2_PADDING_LEN}
  -- Ideal values
  {data_vals : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN}
  {data_len_val : ZMod bn254}
  {paddingStart_val sha2NumBlocks_val : ZMod bn254}
  {sha2NumBits_val : Vector (ZMod bn254) SHA2_NUM_BITS_LEN}
  {sha2Padding_val : Vector (ZMod bn254) SHA2_PADDING_LEN}
  -- Conversion hypotheses
  (h_data        : Converts FVec.conversion state data.data data_vals)
  (_h_data_len   : Converts F.conversion    state data.len data_len_val)
  (h_ps          : Converts F.conversion    state paddingStart paddingStart_val)
  (h_sha_blocks  : Converts F.conversion    state sha2NumBlocks sha2NumBlocks_val)
  (h_sha_bits    : Converts FVec.conversion state sha2NumBytes sha2NumBits_val)
  (h_sha_padding : Converts FVec.conversion state sha2Padding sha2Padding_val)
  :
  ConvertsM FUnit.conversion
    (sha256VerifyPadding data paddingStart sha2NumBlocks sha2NumBytes sha2Padding)
    state
    ()
    (sha256VerifyPaddingSpec (H := H) data_vals paddingStart_val
      sha2NumBlocks_val
      sha2NumBits_val
      sha2Padding_val
    )
:= by
  have h_len_bound : SHA2_PADDING_LEN ≤ MAX_B64U_JWT_NO_SIG_LEN := by decide
  have h_len_bound2 : SHA2_NUM_BITS_LEN ≤ MAX_B64U_JWT_NO_SIG_LEN := by decide
  have h_n_bn254 : MAX_B64U_JWT_NO_SIG_LEN < bn254 := by decide
  have hw_minBits : 2 ^ (minBits' MAX_B64U_JWT_NO_SIG_LEN + 1) < bn254 := by
    have h11 : minBits' MAX_B64U_JWT_NO_SIG_LEN ≤ 11 := by
      unfold minBits'
      split
      · omega
      · rename_i hx
        have hx11 : MAX_B64U_JWT_NO_SIG_LEN < 2 ^ 11 := by decide
        have := (Nat.log2_lt hx).mpr hx11
        omega
    have h2 : (2 : ℕ) ^ (minBits' MAX_B64U_JWT_NO_SIG_LEN + 1) ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4096 : (2 : ℕ) ^ 12 < bn254 := by decide
    omega
  unfold sha256VerifyPadding
  refine convertsM_of_convertsM (constraints1 :=
    let K_val := sha2NumBlocks_val * 512 - paddingStart_val * 8 - 1 - 64
    let kRaw : ZMod bn254 := (((K_val.val % 2 ^ 9) / 8 : ℕ) : ZMod bn254) + 1
    let dataHash_val := hashBytesToFieldSpec H data_vals (sha2NumBlocks_val * 64)
    let paddingPlusLen_val := paddingStart_val + kRaw
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
    (K_val.val < 2 ^ 9 ∧ K_val.val % 8 = 7) ∧
    True ∧ True ∧
    (∀ i : Fin MAX_B64U_JWT_NO_SIG_LEN, data_vals[i].val < 2 ^ 8) ∧
    (((∀ i : Fin SHA2_PADDING_LEN, sha2Padding_val[i].val < 2 ^ 8) ∧
      (paddingStart_val + kRaw).val < 2 ^ minBits' MAX_B64U_JWT_NO_SIG_LEN ∧
      paddingStart_val.val < MAX_B64U_JWT_NO_SIG_LEN ∧
      paddingStart_val.val < (paddingStart_val + kRaw).val) ∧
     isSubstring.accepts H data_vals dataHash_val sha2Padding_val kRaw paddingStart_val = true) ∧
    True ∧
    (sha2Padding_val[0] = 128) ∧
    (∀ i : Fin 63, sha2Padding_val.tail[i] = 0) ∧
    True ∧ True ∧
    (((∀ i : Fin SHA2_NUM_BITS_LEN, sha2NumBits_val[i].val < 2 ^ 8) ∧
      (paddingPlusLen_val + 8).val < 2 ^ minBits' MAX_B64U_JWT_NO_SIG_LEN ∧
      paddingPlusLen_val.val < MAX_B64U_JWT_NO_SIG_LEN ∧
      paddingPlusLen_val.val < (paddingPlusLen_val + 8).val) ∧
     isSubstring.accepts H data_vals dataHash_val sha2NumBits_val 8 paddingPlusLen_val = true) ∧
    (∀ i : Fin SHA2_NUM_BITS_LEN, sha2NumBits_val[i].val < 2 ^ 8) ∧
    True ∧ True ∧ True ∧
    (FArray.toNum
      ((sha2NumBits_val.map fun b ↦ ((num2bitsLsbPureV 8 b).map (· == 1)).reverse).flatten).reverse
     = 8 * paddingStart_val)
  ) ?_ rfl ?hiff
  case hiff =>
    have hKBridge : ∀ {K_val : ZMod bn254}, K_val.val < 2 ^ 9 → K_val.val % 8 = 7 →
        (((K_val.val % 2 ^ 9 / 8 : ℕ) : ZMod bn254) + 1) = ((K_val.val.succ / 8 : ℕ) : ZMod bn254) := by
      intro K_val h1 h2
      rw [Nat.mod_eq_of_lt h1]
      have : K_val.val.succ / 8 = K_val.val / 8 + 1 := by omega
      rw [this]
      push_cast
      ring
    have hTailBridge : ∀ (i : Fin 63), sha2Padding_val.tail[i] = sha2Padding_val[i.succ] := by
      intro i
      simp [Vector.tail]
      congr 1
      omega
    simp only [sha256VerifyPaddingSpec]
    constructor
    · rintro ⟨-, -, -, -, -, -, -, -, -, hK, -, -, hData, ⟨⟨hPad, hBound1, hBound2, hBound3⟩, hAccepts1⟩, -,
        hFirst, hTail, -, -, ⟨⟨hBits, hBound4, hBound5, hBound6⟩, hAccepts2⟩, hBits2, -, -, -, hHorner⟩
      have hBridge := hKBridge hK.1 hK.2
      rw [hBridge] at hBound1 hBound3 hAccepts1 hBound4 hBound5 hBound6 hAccepts2
      refine ⟨hData, hPad, hBits, hK.1, hK.2, hFirst, fun i ↦ (hTailBridge i) ▸ hTail i, ?_,
        hBound1, hBound2, hBound3, hAccepts1, hBound4, hBound5, hBound6, hAccepts2⟩
      rw [← bigEndianBytes_eq_horner sha2NumBits_val hBits]
      exact hHorner
    · rintro ⟨hData, hPad, hBits, hK1, hK2, hFirst, hTailSucc, hHornerEq,
        hBound1, hBound2, hBound3, hAccepts1, hBound4, hBound5, hBound6, hAccepts2⟩
      have hBridge := hKBridge hK1 hK2
      rw [← hBridge] at hBound1 hBound3 hAccepts1 hBound4 hBound5 hBound6 hAccepts2
      refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        ⟨hK1, hK2⟩, trivial, trivial, hData, ⟨⟨hPad, hBound1, hBound2, hBound3⟩, hAccepts1⟩, trivial,
        hFirst, fun i ↦ (hTailBridge i).symm ▸ hTailSucc i, trivial, trivial,
        ⟨⟨hBits, hBound4, hBound5, hBound6⟩, hAccepts2⟩, hBits, trivial, trivial, trivial, ?_⟩
      rw [bigEndianBytes_eq_horner sha2NumBits_val hBits]
      exact hHornerEq
  -- Stage 1: `mkF 512`.
  have h1 := mkF.convertsM (p := bn254) (a := (512 : ZMod bn254)) (state := state)
  replace h_ps := converts_skip h1 h_ps
  replace h_sha_blocks := converts_skip h1 h_sha_blocks
  replace h_sha_bits := converts_skip h1 h_sha_bits
  replace h_sha_padding := converts_skip h1 h_sha_padding
  replace h_data := converts_skip h1 h_data
  apply convertsM_bind_and h1
  -- Stage 2: `mkMul sha2NumBlocks <512>` (`blockBits`).
  have h2 := mkMul.convertsM h_sha_blocks h1.result
  have h_blockBits := h2.result
  replace h_ps := converts_skip h2 h_ps
  replace h_sha_blocks := converts_skip h2 h_sha_blocks
  replace h_sha_bits := converts_skip h2 h_sha_bits
  replace h_sha_padding := converts_skip h2 h_sha_padding
  replace h_data := converts_skip h2 h_data
  apply convertsM_bind_and h2
  generalize hs2 :
    (mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getState
      ((mkF (512:ZMod bn254)).getState state) = s2 at *
  -- Stage 3: `mkF 8` (for `paddingStartBits`).
  have h3 : ConvertsM F.conversion (mkF (8 : ZMod bn254)) s2 (8 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h3 h_ps
  replace h_sha_blocks := converts_skip h3 h_sha_blocks
  replace h_sha_bits := converts_skip h3 h_sha_bits
  replace h_sha_padding := converts_skip h3 h_sha_padding
  replace h_data := converts_skip h3 h_data
  replace h_blockBits := converts_skip h3 h_blockBits
  apply convertsM_bind_and h3
  -- Stage 4: `mkMul paddingStart <8>` (`paddingStartBits`).
  have h4 := mkMul.convertsM h_ps h3.result
  have h_paddingStartBits := h4.result
  replace h_ps := converts_skip h4 h_ps
  replace h_sha_blocks := converts_skip h4 h_sha_blocks
  replace h_sha_bits := converts_skip h4 h_sha_bits
  replace h_sha_padding := converts_skip h4 h_sha_padding
  replace h_data := converts_skip h4 h_data
  replace h_blockBits := converts_skip h4 h_blockBits
  apply convertsM_bind_and h4
  -- Stage 5: `blockBits - paddingStartBits` (`diff1`).
  have h5 := mkSub.convertsM h_blockBits h_paddingStartBits
  have h_diff1 := h5.result
  replace h_ps := converts_skip h5 h_ps
  replace h_sha_blocks := converts_skip h5 h_sha_blocks
  replace h_sha_bits := converts_skip h5 h_sha_bits
  replace h_sha_padding := converts_skip h5 h_sha_padding
  replace h_data := converts_skip h5 h_data
  apply convertsM_bind_and h5
  generalize hs3 :
    (mkSub
          ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
            ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
          ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
            ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getState
      ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState
        ((mkF (8:ZMod bn254)).getState s2)) = s3 at *
  -- Stage 6: `mkF 1`.
  have h6 : ConvertsM F.conversion (mkF (1 : ZMod bn254)) s3 (1 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h6 h_ps
  replace h_sha_blocks := converts_skip h6 h_sha_blocks
  replace h_sha_bits := converts_skip h6 h_sha_bits
  replace h_sha_padding := converts_skip h6 h_sha_padding
  replace h_data := converts_skip h6 h_data
  replace h_diff1 := converts_skip h6 h_diff1
  apply convertsM_bind_and h6
  -- Stage 7: `diff1 - 1` (`diff2`).
  have h7 := mkSub.convertsM h_diff1 h6.result
  have h_diff2 := h7.result
  replace h_ps := converts_skip h7 h_ps
  replace h_sha_blocks := converts_skip h7 h_sha_blocks
  replace h_sha_bits := converts_skip h7 h_sha_bits
  replace h_sha_padding := converts_skip h7 h_sha_padding
  replace h_data := converts_skip h7 h_data
  apply convertsM_bind_and h7
  generalize hs4 :
    (mkSub
          ((mkSub
                ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
                  ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
                ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
                  ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getResult
            ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState
              ((mkF (8:ZMod bn254)).getState s2)).numAlloc
            ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState
              ((mkF (8:ZMod bn254)).getState s2)).σ)
          ((mkF (1:ZMod bn254)).getResult s3.numAlloc s3.σ)).getState
      ((mkF (1:ZMod bn254)).getState s3) = s4 at *
  -- Stage 8: `mkF 64`.
  have h8 : ConvertsM F.conversion (mkF (64 : ZMod bn254)) s4 (64 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h8 h_ps
  replace h_sha_blocks := converts_skip h8 h_sha_blocks
  replace h_sha_bits := converts_skip h8 h_sha_bits
  replace h_sha_padding := converts_skip h8 h_sha_padding
  replace h_data := converts_skip h8 h_data
  replace h_diff2 := converts_skip h8 h_diff2
  apply convertsM_bind_and h8
  -- Stage 9: `diff2 - 64` (`K`).
  have h9 := mkSub.convertsM h_diff2 h8.result
  have h_K := h9.result
  replace h_ps := converts_skip h9 h_ps
  replace h_sha_blocks := converts_skip h9 h_sha_blocks
  replace h_sha_bits := converts_skip h9 h_sha_bits
  replace h_sha_padding := converts_skip h9 h_sha_padding
  replace h_data := converts_skip h9 h_data
  apply convertsM_bind_and h9
  -- Stage 10: `kPlus1Div8 K`.
  have h10 := kPlus1Div8.convertsM h_K
  have h_kraw := h10.result
  replace h_ps := converts_skip h10 h_ps
  replace h_sha_blocks := converts_skip h10 h_sha_blocks
  replace h_sha_bits := converts_skip h10 h_sha_bits
  replace h_sha_padding := converts_skip h10 h_sha_padding
  replace h_data := converts_skip h10 h_data
  apply convertsM_bind_and h10
  generalize hs5 :
    (kPlus1Div8
          ((mkSub
                ((mkSub
                      ((mkSub
                            ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
                              ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
                            ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
                              ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getResult
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState
                            ((mkF (8:ZMod bn254)).getState s2)).numAlloc
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).σ)
                      ((mkF (1:ZMod bn254)).getResult s3.numAlloc s3.σ)).getResult
                  ((mkF (1:ZMod bn254)).getState s3).numAlloc ((mkF (1:ZMod bn254)).getState s3).σ)
                ((mkF (64:ZMod bn254)).getResult s4.numAlloc s4.σ)).getResult
            ((mkF (64:ZMod bn254)).getState s4).numAlloc ((mkF (64:ZMod bn254)).getState s4).σ)).getState
      ((mkSub
            ((mkSub
                  ((mkSub
                        ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
                          ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
                          ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getResult
                    ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).numAlloc
                    ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).σ)
                  ((mkF (1:ZMod bn254)).getResult s3.numAlloc s3.σ)).getResult
              ((mkF (1:ZMod bn254)).getState s3).numAlloc ((mkF (1:ZMod bn254)).getState s3).σ)
            ((mkF (64:ZMod bn254)).getResult s4.numAlloc s4.σ)).getState
        ((mkF (64:ZMod bn254)).getState s4)) = s5 at *
  -- Stage 11: `mkF 64` (for `paddedLen`).
  have h11 : ConvertsM F.conversion (mkF (64 : ZMod bn254)) s5 (64 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h11 h_ps
  replace h_sha_blocks := converts_skip h11 h_sha_blocks
  replace h_sha_bits := converts_skip h11 h_sha_bits
  replace h_sha_padding := converts_skip h11 h_sha_padding
  replace h_data := converts_skip h11 h_data
  replace h_kraw := converts_skip h11 h_kraw
  apply convertsM_bind_and h11
  -- Stage 12: `mkMul sha2NumBlocks <64>` (`paddedLen`).
  have h12 := mkMul.convertsM h_sha_blocks h11.result
  have h_paddedLen := h12.result
  replace h_ps := converts_skip h12 h_ps
  replace h_sha_bits := converts_skip h12 h_sha_bits
  replace h_sha_padding := converts_skip h12 h_sha_padding
  replace h_data := converts_skip h12 h_data
  replace h_kraw := converts_skip h12 h_kraw
  apply convertsM_bind_and h12
  -- Stage 13: `hashBytesToField {data with len := paddedLen}` (`dataHash`).
  generalize hPaddedLenRef :
    (mkMul sha2NumBlocks ((mkF (64 : ZMod bn254)).getResult s5.numAlloc s5.σ)).getResult
      ((mkF (64 : ZMod bn254)).getState s5).numAlloc ((mkF (64 : ZMod bn254)).getState s5).σ
    = paddedLenRef at *
  have h13 := hashBytesToField.convertsM (input := {data with len := paddedLenRef}) h_H h_data h_paddedLen
    (by decide : MAX_B64U_JWT_NO_SIG_LEN ≤ 1953)
  have h_hash := h13.result
  replace h_ps := converts_skip h13 h_ps
  replace h_sha_bits := converts_skip h13 h_sha_bits
  replace h_sha_padding := converts_skip h13 h_sha_padding
  replace h_data := converts_skip h13 h_data
  replace h_kraw := converts_skip h13 h_kraw
  apply convertsM_bind_and h13
  generalize hKPlus1Div8Ref :
    (kPlus1Div8 ((mkSub
                ((mkSub
                      ((mkSub
                            ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
                              ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
                            ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
                              ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getResult
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState
                            ((mkF (8:ZMod bn254)).getState s2)).numAlloc
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).σ)
                      ((mkF (1:ZMod bn254)).getResult s3.numAlloc s3.σ)).getResult
                  ((mkF (1:ZMod bn254)).getState s3).numAlloc ((mkF (1:ZMod bn254)).getState s3).σ)
                ((mkF (64:ZMod bn254)).getResult s4.numAlloc s4.σ)).getResult
            ((mkF (64:ZMod bn254)).getState s4).numAlloc ((mkF (64:ZMod bn254)).getState s4).σ)).getResult
    ((mkSub
            ((mkSub
                  ((mkSub
                        ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
                          ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
                          ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getResult
                    ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).numAlloc
                    ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).σ)
                  ((mkF (1:ZMod bn254)).getResult s3.numAlloc s3.σ)).getResult
              ((mkF (1:ZMod bn254)).getState s3).numAlloc ((mkF (1:ZMod bn254)).getState s3).σ)
            ((mkF (64:ZMod bn254)).getResult s4.numAlloc s4.σ)).getState
        ((mkF (64:ZMod bn254)).getState s4)).numAlloc ((mkSub
            ((mkSub
                  ((mkSub
                        ((mkMul sha2NumBlocks ((mkF (512:ZMod bn254)).getResult state.numAlloc state.σ)).getResult
                          ((mkF (512:ZMod bn254)).getState state).numAlloc ((mkF (512:ZMod bn254)).getState state).σ)
                        ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getResult
                          ((mkF (8:ZMod bn254)).getState s2).numAlloc ((mkF (8:ZMod bn254)).getState s2).σ)).getResult
                    ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).numAlloc
                    ((mkMul paddingStart ((mkF (8:ZMod bn254)).getResult s2.numAlloc s2.σ)).getState ((mkF (8:ZMod bn254)).getState s2)).σ)
                  ((mkF (1:ZMod bn254)).getResult s3.numAlloc s3.σ)).getResult
              ((mkF (1:ZMod bn254)).getState s3).numAlloc ((mkF (1:ZMod bn254)).getState s3).σ)
            ((mkF (64:ZMod bn254)).getResult s4.numAlloc s4.σ)).getState
        ((mkF (64:ZMod bn254)).getState s4)).σ
    = kPlus1Div8Ref at *
  -- Stage 14: `assertIsSubstring (by decide) data.data dataHash paddingFStr paddingStart`.
  have h14 := assertIsSubstring.convertsM
    (substr := (⟨sha2Padding, kPlus1Div8Ref⟩ : FString bn254 SHA2_PADDING_LEN))
    h_H h_len_bound h_data h_hash h_sha_padding h_kraw h_ps
    (by decide : SHA2_PADDING_LEN ≤ 1953) h_n_bn254 hw_minBits
  replace h_ps := converts_skip h14 h_ps
  replace h_sha_bits := converts_skip h14 h_sha_bits
  replace h_sha_padding := converts_skip h14 h_sha_padding
  replace h_data := converts_skip h14 h_data
  replace h_hash := converts_skip h14 h_hash
  replace h_kraw := converts_skip h14 h_kraw
  apply convertsM_bind_and h14
  generalize hs12 :
    (mkMul sha2NumBlocks ((mkF (64:ZMod bn254)).getResult s5.numAlloc s5.σ)).getState
      ((mkF (64:ZMod bn254)).getState s5) = s12 at *
  generalize hDataHashState :
    (hashBytesToField { data := data.data, len := paddedLenRef }).getState s12 = state13 at *
  generalize hDataHashRef :
    (hashBytesToField { data := data.data, len := paddedLenRef }).getResult s12.numAlloc s12.σ
    = dataHashRef at *
  generalize hs14 :
    (assertIsSubstring h_len_bound data.data dataHashRef
      ({ data := sha2Padding, len := kPlus1Div8Ref } : FString bn254 SHA2_PADDING_LEN) paddingStart).getState
      state13 = s14 at *
  -- Stage 15: `mkF 128`.
  have h15 : ConvertsM F.conversion (mkF (128 : ZMod bn254)) s14 (128 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h15 h_ps
  replace h_sha_bits := converts_skip h15 h_sha_bits
  replace h_sha_padding := converts_skip h15 h_sha_padding
  replace h_kraw := converts_skip h15 h_kraw
  replace h_hash := converts_skip h15 h_hash
  replace h_data := converts_skip h15 h_data
  apply convertsM_bind_and h15
  -- Stage 16: `assert_eq sha2Padding[0]! <128>`.
  have h16 := assert_eq.convertsM (getElemBang_of_converts h_sha_padding 0 (by decide)) h15.result
  replace h_ps := converts_skip h16 h_ps
  replace h_sha_bits := converts_skip h16 h_sha_bits
  replace h_sha_padding := converts_skip h16 h_sha_padding
  replace h_kraw := converts_skip h16 h_kraw
  replace h_hash := converts_skip h16 h_hash
  replace h_data := converts_skip h16 h_data
  apply convertsM_bind_and h16
  -- Stage 17: tail-zero assertion.
  have h17 := by
    apply convertsM_foldlM_constraints (C_acc := FUnit.conversion) (init := ()) (init_val := ())
      (f_spec := fun (_ : Unit) (_ : ZMod bn254) ↦ ())
      (step_constraints := fun (x_val : ZMod bn254) ↦ x_val = 0)
      (fun i ↦ FVec.converts_getElem (FVec.converts_tail h_sha_padding) i.isLt)
      FUnit.converts
    intro state' acc acc_val x x_val _ h_x
    have hm := mkF.convertsM (p := bn254) (a := (0 : ZMod bn254)) (state := state')
    exact convertsM_of_convertsM (convertsM_bind_and hm (assert_eq.convertsM (converts_skip hm h_x) hm.result))
      rfl (by simp)
  replace h_ps := converts_skip h17 h_ps
  replace h_sha_bits := converts_skip h17 h_sha_bits
  replace h_kraw := converts_skip h17 h_kraw
  replace h_hash := converts_skip h17 h_hash
  replace h_data := converts_skip h17 h_data
  apply convertsM_bind_and h17
  generalize hs17 :
    (Vector.foldlM (fun _ x ↦ do assert_eq x (← mkF (0 : ZMod bn254))) () sha2Padding.tail).getState
      ((assert_eq sha2Padding[0]! ((mkF (128 : ZMod bn254)).getResult s14.numAlloc s14.σ)).getState
        ((mkF (128 : ZMod bn254)).getState s14)) = s17 at *
  -- Stage 18: `mkF 8` (`eightLen`).
  have h18 : ConvertsM F.conversion (mkF (8 : ZMod bn254)) s17 (8 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h18 h_ps
  replace h_sha_bits := converts_skip h18 h_sha_bits
  replace h_kraw := converts_skip h18 h_kraw
  replace h_hash := converts_skip h18 h_hash
  replace h_data := converts_skip h18 h_data
  apply convertsM_bind_and h18
  -- Stage 19: `paddingStart + KPlus1Div8` (`paddingPlusLen`).
  have h19 := mkAdd.convertsM h_ps h_kraw
  have h_paddingPlusLen := h19.result
  replace h_ps := converts_skip h19 h_ps
  replace h_sha_bits := converts_skip h19 h_sha_bits
  replace h_hash := converts_skip h19 h_hash
  replace h_data := converts_skip h19 h_data
  apply convertsM_bind_and h19
  -- Stage 20: `assertIsSubstring (by decide) data.data dataHash numBitsFStr paddingPlusLen`.
  have h20 := assertIsSubstring.convertsM
    (substr := (⟨sha2NumBytes, (mkF (8 : ZMod bn254)).getResult s17.numAlloc s17.σ⟩ : FString bn254 SHA2_NUM_BITS_LEN))
    h_H h_len_bound2 h_data h_hash h_sha_bits (converts_skip h19 h18.result) h_paddingPlusLen
    (by decide : SHA2_NUM_BITS_LEN ≤ 1953) h_n_bn254 hw_minBits
  replace h_ps := converts_skip h20 h_ps
  replace h_sha_bits := converts_skip h20 h_sha_bits
  apply convertsM_bind_and h20
  generalize hs18 : (mkF (8:ZMod bn254)).getState s17 = s18 at *
  generalize hs19 : (mkAdd paddingStart kPlus1Div8Ref).getState s18 = s19 at *
  generalize hs20 :
    (assertIsSubstring h_len_bound2 data.data dataHashRef
        ({ data := sha2NumBytes, len := (mkF (8:ZMod bn254)).getResult s17.numAlloc s17.σ } : FString bn254 SHA2_NUM_BITS_LEN)
        ((mkAdd paddingStart kPlus1Div8Ref).getResult s18.numAlloc s18.σ)).getState s19 = s20 at *
  -- Stage 21: `Packing.bytes2BigEndianBits sha2NumBytes`.
  have h21 := Packing.bytes2BigEndianBits.convertsM h_sha_bits
  have h_lBits := h21.result
  replace h_ps := converts_skip h21 h_ps
  apply convertsM_bind_and h21
  generalize hs21 : (Packing.bytes2BigEndianBits sha2NumBytes).getState s20 = s21 at *
  -- Stage 22: `Packing.bigEndianBits2Num lBits`.
  have h22 := Packing.bigEndianBits2Num.convertsM h_lBits
  have h_lDecoded := h22.result
  replace h_ps := converts_skip h22 h_ps
  apply convertsM_bind_and h22
  generalize hs22 :
    (Packing.bigEndianBits2Num ((Packing.bytes2BigEndianBits sha2NumBytes).getResult s20.numAlloc s20.σ)).getState
      s21 = s22 at *
  -- Stage 23: `mkF 8` (`eight`).
  have h23 : ConvertsM F.conversion (mkF (8 : ZMod bn254)) s22 (8 : ZMod bn254) True := mkF.convertsM
  replace h_ps := converts_skip h23 h_ps
  replace h_lDecoded := converts_skip h23 h_lDecoded
  apply convertsM_bind_and h23
  -- Stage 24: `eight * paddingStart` (`rhs`).
  have h24 := mkMul.convertsM h23.result h_ps
  replace h_lDecoded := converts_skip h24 h_lDecoded
  apply convertsM_bind_and h24
  -- Stage 25 (final): `assert_eq lDecoded rhs`.
  exact assert_eq.convertsM h_lDecoded h24.result

end sha256VerifyPadding

namespace sha256VerifiedDigest

open Clap Lang FString FArray Primes Poseidon RandomOracle

def sha256VerifiedDigestSpec
  (data : Vector (ZMod bn254) MAX_B64U_JWT_NO_SIG_LEN)
  (data_len : ZMod bn254)
  (paddingStart : ZMod bn254)
  (sha2NumBlocks : ZMod bn254)
  (sha2NumBytes : Vector (ZMod bn254) SHA2_NUM_BITS_LEN)
  (sha2Padding : Vector (ZMod bn254) SHA2_PADDING_LEN) :
  Vector (ZMod bn254) 4
:= by
  sorry

lemma convertsM {H : HashFn} {state}
  {data : FString bn254 MAX_B64U_JWT_NO_SIG_LEN}
  {paddingStart : F bn254}
  {sha2NumBlocks : F bn254}
  {sha2NumBytes : FVec bn254 SHA2_NUM_BITS_LEN}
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
  (h_sha_bits : Converts FVec.conversion state sha2NumBytes sha2NumBits_val)
  (h_sha_padding : Converts FVec.conversion state sha2Padding sha2Padding_val)
  :
  ConvertsM FVec.conversion
    (sha256VerifiedDigest data paddingStart sha2NumBlocks sha2NumBytes sha2Padding)
    state
    (sha256VerifiedDigestSpec data_vals data_len_val paddingStart_val
      sha2NumBlocks_val
      sha2NumBits_val
      sha2Padding_val
    )
    (sha256VerifyPadding.sha256VerifyPaddingSpec (H := H) data_vals paddingStart_val
      sha2NumBlocks_val
      sha2NumBits_val
      sha2Padding_val
    )
:= sorry

end sha256VerifiedDigest
