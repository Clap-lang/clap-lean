import Clap.SoundComplete.R1CSFile

/-! The bytes the writers emit, chunk by chunk in any monad, and the reader reading them back. -/

namespace Clap.SoundComplete

open Serialize

/-! ### Little-endian bytes -/

/-- The four bytes of a 32-bit number, low byte first. -/
def u32le (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-- The eight bytes of a 64-bit number, low byte first. -/
def u64le (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
    (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]

/-- The bytes of `n` in `limbs` little-endian 64-bit words. -/
def fieldLE (n : ℕ) : ℕ → List UInt8
  | 0 => []
  | limbs + 1 => u64le n.toUInt64 ++ fieldLE (n >>> 64) limbs

/-- `pushU32` appends the four bytes of `x`. -/
theorem pushU32_data (out : ByteArray) (x : UInt32) :
    (pushU32 out x).data.toList = out.data.toList ++ u32le x := by
  simp [pushU32, u32le, ByteArray.push]

/-- `pushU64` appends the eight bytes of `x`. -/
theorem pushU64_data (out : ByteArray) (x : UInt64) :
    (pushU64 out x).data.toList = out.data.toList ++ u64le x := by
  simp [pushU64, u64le, ByteArray.push]

/-- `pushField` appends the bytes of `n` in `limbs` words. -/
theorem pushField_data (out : ByteArray) (n limbs : ℕ) :
    (pushField out n limbs).data.toList = out.data.toList ++ fieldLE n limbs := by
  induction limbs generalizing out n with
  | zero => simp [pushField, fieldLE]
  | succ l ih => simp [pushField, fieldLE, ih, pushU64_data]

/-- A 32-bit number takes four bytes. -/
@[simp] theorem length_u32le (x : UInt32) : (u32le x).length = 4 := rfl
/-- A 64-bit number takes eight bytes. -/
@[simp] theorem length_u64le (x : UInt64) : (u64le x).length = 8 := rfl

/-- `limbs` words take `8 * limbs` bytes. -/
theorem length_fieldLE (n limbs : ℕ) : (fieldLE n limbs).length = 8 * limbs := by
  induction limbs generalizing n with
  | zero => rfl
  | succ l ih => simp [fieldLE, ih, u64le]; omega

/-- An empty byte array has no bytes, whatever its capacity. -/
theorem data_emptyWithCapacity (n : ℕ) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl

/-- Byte arrays with the same bytes are equal. -/
theorem eq_of_data_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.ext' h)

/-- `pushField` on `a ++ b` keeps `a` in front. -/
theorem pushField_append (a b : ByteArray) (n limbs : ℕ) :
    pushField (a ++ b) n limbs = a ++ pushField b n limbs :=
  eq_of_data_toList (by simp only [pushField_data, ByteArray.toList_data_append, List.append_assoc])

/-! ### The bytes of the values -/

/-- The bytes of a term, its wire then its coefficient. -/
def termLE (fs : ℕ) (t : UInt32 × ℕ) : List UInt8 := u32le t.1 ++ fieldLE t.2 (fs / 8)

/-- The bytes of a linear combination, its number of terms then the terms. -/
def lcLE (fs : ℕ) (terms : Array (UInt32 × ℕ)) : List UInt8 :=
  u32le terms.size.toUInt32 ++ (terms.toList.map (termLE fs)).flatten

/-- The bytes of a constraint, its three linear combinations. -/
def constraintLE (fs : ℕ) (c : Constraint) : List UInt8 :=
  lcLE fs c.termsA ++ lcLE fs c.termsB ++ lcLE fs c.termsC

/-- Writing terms one at a time appends the bytes of each. -/
theorem foldl_terms_data (fs : ℕ) (out : ByteArray) (l : List (UInt32 × ℕ)) :
    (l.foldl (fun out (x : UInt32 × ℕ) ↦ pushField (pushU32 out x.1) x.2 (fs / 8)) out).data.toList
      = out.data.toList ++ (l.map (termLE fs)).flatten := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih => simp [ih, pushField_data, pushU32_data, termLE]

/-- `Constraint.pushBytes` appends the bytes of the constraint. -/
theorem pushBytes_data (fs : ℕ) (out : ByteArray) (c : Constraint) :
    (c.pushBytes fs out).data.toList = out.data.toList ++ constraintLE fs c := by
  simp only [Constraint.pushBytes, constraintLE, lcLE, ← Array.foldl_toList, foldl_terms_data,
    pushU32_data, List.append_assoc]

/-- `Constraint.pushBytes` on `a ++ b` keeps `a` in front. -/
theorem pushBytes_append (fs : ℕ) (a b : ByteArray) (c : Constraint) :
    c.pushBytes fs (a ++ b) = a ++ c.pushBytes fs b :=
  eq_of_data_toList (by simp only [pushBytes_data, ByteArray.toList_data_append, List.append_assoc])

/-- Writing constraints one at a time appends the bytes of each. -/
theorem foldl_pushBytes_data (fs : ℕ) (out : ByteArray) (l : List Constraint) :
    (l.foldl (fun out c ↦ c.pushBytes fs out) out).data.toList =
      out.data.toList ++ (l.map (constraintLE fs)).flatten := by
  induction l generalizing out with
  | nil => simp only [List.foldl_nil, List.map_nil, List.flatten_nil, List.append_nil]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, pushBytes_data, List.append_assoc, List.map_cons,
      List.flatten_cons]

/-- Writing values one at a time appends the bytes of each. -/
theorem foldl_pushField_data (limbs : ℕ) (out : ByteArray) (l : List ℕ) :
    (l.foldl (fun out v ↦ pushField out v limbs) out).data.toList =
      out.data.toList ++ (l.map fun v ↦ fieldLE v limbs).flatten := by
  induction l generalizing out with
  | nil => simp only [List.foldl_nil, List.map_nil, List.flatten_nil, List.append_nil]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, pushField_data, List.append_assoc, List.map_cons,
      List.flatten_cons]

/-- Writing 64-bit numbers one at a time appends the bytes of each. -/
theorem foldl_pushU64_data (out : ByteArray) (l : List UInt64) :
    (l.foldl pushU64 out).data.toList = out.data.toList ++ (l.map u64le).flatten := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih => simp [ih, pushU64_data]

/-- The bytes of a header, field by field. -/
def headerLE (h : Header) : List UInt8 :=
  u32le h.fieldElemSize ++ fieldLE h.prime (h.fieldElemSize.toNat / 8) ++ u32le h.nWires ++
    u32le h.nPubOut ++ u32le h.nPubIn ++ u32le h.nPrvIn ++ u64le h.nLabels ++ u32le h.mConstraints

/-- `Header.bytes` writes the bytes of the header. -/
theorem header_bytes_data (h : Header) : h.bytes.data.toList = headerLE h := by
  simp [Header.bytes, headerLE, pushU32_data, pushU64_data, pushField_data, data_emptyWithCapacity]

/-- The bytes of a section header, its type then its size. -/
def sectionLE (type : UInt32) (size : ℕ) : List UInt8 := u32le type ++ u64le size.toUInt64

/-- `sectionHeader` writes the bytes of a section header. -/
theorem sectionHeader_data (type : UInt32) (size : ℕ) :
    (sectionHeader type size).data.toList = sectionLE type size := by
  simp [sectionHeader, sectionLE, pushU32_data, pushU64_data, data_emptyWithCapacity]

/-- `prologue` writes the magic, the version and the number of sections. -/
theorem prologue_data (magic : String) (version n : UInt32) :
    (prologue magic version n).data.toList =
      magic.toUTF8.data.toList ++ u32le version ++ u32le n := by
  simp [prologue, pushU32_data]

/-- A term takes four bytes and eight for each word of its coefficient. -/
theorem length_termLE (fs : ℕ) (t : UInt32 × ℕ) : (termLE fs t).length = 4 + 8 * (fs / 8) := by
  simp [termLE, length_fieldLE]

/-- Summing a constant over a list gives the length times the constant. -/
theorem sum_map_const {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul]; omega

/-- A linear combination takes four bytes and the bytes of its terms. -/
theorem length_lcLE (fs : ℕ) (terms : Array (UInt32 × ℕ)) :
    (lcLE fs terms).length = 4 + terms.size * (4 + 8 * (fs / 8)) := by
  simp only [lcLE, List.length_append, length_u32le, List.length_flatten, List.map_map]
  rw [show (List.length ∘ termLE fs) = fun _ ↦ 4 + 8 * (fs / 8) from
    funext (length_termLE fs)]
  simp

/-- When `fs` is a multiple of 8, a constraint takes `byteSize fs` bytes. -/
theorem length_constraintLE {fs : ℕ} (hfs : 8 ∣ fs) (c : Constraint) :
    (constraintLE fs c).length = c.byteSize fs := by
  obtain ⟨k, rfl⟩ := hfs
  simp only [constraintLE, List.length_append, length_lcLE, Constraint.byteSize]
  rw [show 8 * k / 8 = k by omega, Nat.add_mul, Nat.add_mul]
  omega

/-- When `fs` is a multiple of 8, the constraints take the bytes that the size fold adds up. -/
theorem length_constraints {fs : ℕ} (hfs : 8 ∣ fs) (cs : List Constraint) (acc : ℕ) :
    acc + ((cs.map (constraintLE fs)).flatten).length =
      cs.foldl (fun size c ↦ size + c.byteSize fs) acc := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.foldl_cons,
      length_constraintLE hfs, ← ih]
    omega

/-- When the field size is a multiple of 8, a header takes `byteSize` bytes. -/
theorem length_headerLE {h : Header} (hfs : 8 ∣ h.fieldElemSize.toNat) :
    (headerLE h).length = h.byteSize := by
  simp only [headerLE, List.length_append, length_u32le, length_u64le, length_fieldLE,
    Header.byteSize]
  omega

/-- Each label takes eight bytes. -/
theorem length_labels (l : List UInt64) : ((l.map u64le).flatten).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

/-- The field size is a multiple of 8. -/
theorem dvd_fieldSizeFor (prime : ℕ) : 8 ∣ fieldSizeFor prime :=
  ⟨Nat.log2 prime / 64 + 1, by simp [fieldSizeFor, Nat.mul_comm]⟩

/-- The prime fits the words of its field size. -/
theorem lt_fieldSizeFor (prime : ℕ) : prime < 2 ^ (64 * (fieldSizeFor prime / 8)) := by
  have h₁ : fieldSizeFor prime / 8 = Nat.log2 prime / 64 + 1 := by simp [fieldSizeFor]
  rw [h₁]
  calc prime < 2 ^ (Nat.log2 prime + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (64 * (Nat.log2 prime / 64 + 1)) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### The chunk loop -/

/-- The chunks that writing `l` after `buf` emits, and the buffer left at the end. -/
def flush {α : Type} (push : ByteArray → α → ByteArray) :
    List α → ByteArray → List ByteArray × ByteArray
  | [], buf => ([], buf)
  | x :: xs, buf =>
    if (push buf x).size ≥ chunkSize then
      (push buf x :: (flush push xs (.emptyWithCapacity chunkSize)).1,
        (flush push xs (.emptyWithCapacity chunkSize)).2)
    else flush push xs (push buf x)

/-- One step of the writers' loop, which emits the buffer once it reaches `chunkSize`. -/
def flushStep {m : Type → Type} [Monad m] {α : Type} (push : ByteArray → α → ByteArray)
    (emit : ByteArray → m Unit) (x : α) (buf : ByteArray) : m (ForInStep ByteArray) :=
  if (push buf x).size ≥ chunkSize then do
    emit (push buf x)
    pure (.yield (.emptyWithCapacity chunkSize))
  else pure (.yield (push buf x))

/-- The writers' loop emits the chunks of `flush` and returns its last buffer. -/
theorem forIn_flushStep {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (push : ByteArray → α → ByteArray) (emit : ByteArray → m Unit) :
    ∀ (l : List α) (buf : ByteArray), forIn l buf (flushStep push emit) =
      do (flush push l buf).1.forM emit; pure (flush push l buf).2
  | [], buf => by
    simp only [List.forIn_nil, flush, List.forM_eq_forM, List.forM_nil, bind_pure_comp,
      map_pure]
  | x :: xs, buf => by
    rw [List.forIn_cons]
    by_cases h : (push buf x).size ≥ chunkSize
    · simp only [flushStep, ge_iff_le, h, ↓reduceIte, bind_pure_comp, forIn_flushStep push emit xs,
        List.forM_eq_forM, bind_map_left, flush, List.forM_cons, map_bind]
    · simp only [flushStep, ge_iff_le, h, ↓reduceIte, forIn_flushStep push emit xs,
        List.forM_eq_forM, bind_pure_comp, pure_bind, flush]

/-- When `push` keeps the front of its buffer, a fold of `push` keeps it too. -/
theorem foldl_push_append {α : Type} (push : ByteArray → α → ByteArray)
    (hpush : ∀ a b x, push (a ++ b) x = a ++ push b x) :
    ∀ (l : List α) (a b : ByteArray), l.foldl push (a ++ b) = a ++ l.foldl push b
  | [], _, _ => rfl
  | x :: xs, a, b => by simp only [List.foldl_cons, hpush, foldl_push_append push hpush xs]

/-- The chunks of `flush` and its last buffer hold every byte written. -/
theorem flush_append {α : Type} (push : ByteArray → α → ByteArray)
    (hpush : ∀ a b x, push (a ++ b) x = a ++ push b x) :
    ∀ (l : List α) (buf acc : ByteArray),
      (flush push l buf).1.foldl (· ++ ·) acc ++ (flush push l buf).2 = acc ++ l.foldl push buf
  | [], _, _ => rfl
  | x :: xs, buf, acc => by
    unfold flush
    split
    · rw [List.foldl_cons, flush_append push hpush xs, List.foldl_cons, ByteArray.append_assoc,
        ← foldl_push_append push hpush xs, show ByteArray.emptyWithCapacity chunkSize =
          ByteArray.empty from rfl, ByteArray.append_empty]
    · rw [flush_append push hpush xs, List.foldl_cons]

/-- Appending each chunk to a list appends them all. -/
theorem forM_modify_concat (l acc : List ByteArray) :
    (l.forM (m := StateM (List ByteArray)) fun b ↦ modify (·.concat b)).run acc =
      pure ((), acc ++ l) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.concat_eq_append, List.forM_eq_forM, List.forM_nil, StateT.run_pure,
      List.append_nil]
  | cons b l ih =>
    simp only [List.forM, StateT.run_bind, StateT.run_modify, pure_bind, ih]
    simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append]

/-- The chunks `encode` emits, section by section. -/
def _root_.Clap.Serialize.R1CSv1.chunkList (r : R1CSv1) : List ByteArray :=
  [prologue "r1cs" 1 3, sectionHeader 2 r.constraintsByteSize] ++
    (flush (fun buf c ↦ c.pushBytes r.header.fieldElemSize.toNat buf) r.constraints.toList
      (.emptyWithCapacity chunkSize)).1 ++
    [(flush (fun buf c ↦ c.pushBytes r.header.fieldElemSize.toNat buf) r.constraints.toList
      (.emptyWithCapacity chunkSize)).2, sectionHeader 1 r.header.byteSize, r.header.bytes,
      sectionHeader 3 (8 * r.wireToLabelMap.size),
      r.wireToLabelMap.foldl pushU64 (.emptyWithCapacity (8 * r.wireToLabelMap.size))]

/-- In any lawful monad `encode` emits `chunkList`. -/
theorem _root_.Clap.Serialize.R1CSv1.encode_eq_chunkList {m : Type → Type} [Monad m]
    [LawfulMonad m] (r : R1CSv1) (emit : ByteArray → m Unit) :
    r.encode emit = r.chunkList.forM emit := by
  have : r.encode emit = (do
      emit (prologue "r1cs" 1 3)
      emit (sectionHeader 2 r.constraintsByteSize)
      let buf ← forIn r.constraints (ByteArray.emptyWithCapacity chunkSize)
        (flushStep (fun buf c ↦ c.pushBytes r.header.fieldElemSize.toNat buf) emit)
      emit buf
      emit (sectionHeader 1 r.header.byteSize)
      emit r.header.bytes
      emit (sectionHeader 3 (8 * r.wireToLabelMap.size))
      emit (r.wireToLabelMap.foldl pushU64 (.emptyWithCapacity (8 * r.wireToLabelMap.size)))) :=
    rfl
  rw [this, ← Array.forIn_toList, forIn_flushStep]
  simp only [List.forM_eq_forM, bind_pure_comp, bind_map_left, R1CSv1.chunkList, List.cons_append,
    List.nil_append, List.forM_cons, List.forM_append, List.forM_nil, id_map']

/-- The chunks `Witness.encode` emits, section by section. -/
def _root_.Clap.Serialize.Witness.chunkList (w : Witness) : List ByteArray :=
  [prologue "wtns" 2 2, sectionHeader 1 (4 + w.n8.toNat + 4),
    pushU32 (pushField (pushU32 .empty w.n8) w.prime (w.n8.toNat / 8)) w.nVars,
    sectionHeader 2 (w.n8.toNat * w.elements.size)] ++
    (flush (fun buf v ↦ pushField buf v (w.n8.toNat / 8)) w.elements.toList
      (.emptyWithCapacity chunkSize)).1 ++
    [(flush (fun buf v ↦ pushField buf v (w.n8.toNat / 8)) w.elements.toList
      (.emptyWithCapacity chunkSize)).2]

/-- In any lawful monad `Witness.encode` emits `chunkList`. -/
theorem _root_.Clap.Serialize.Witness.encode_eq_chunkList {m : Type → Type} [Monad m]
    [LawfulMonad m] (w : Witness) (emit : ByteArray → m Unit) :
    w.encode emit = w.chunkList.forM emit := by
  have : w.encode emit = (do
      emit (prologue "wtns" 2 2)
      emit (sectionHeader 1 (4 + w.n8.toNat + 4))
      emit (pushU32 (pushField (pushU32 .empty w.n8) w.prime (w.n8.toNat / 8)) w.nVars)
      emit (sectionHeader 2 (w.n8.toNat * w.elements.size))
      let buf ← forIn w.elements (ByteArray.emptyWithCapacity chunkSize)
        (flushStep (fun buf v ↦ pushField buf v (w.n8.toNat / 8)) emit)
      emit buf) :=
    rfl
  rw [this, ← Array.forIn_toList, forIn_flushStep]
  simp only [List.forM_eq_forM, bind_pure_comp, bind_map_left, Witness.chunkList, List.cons_append,
    List.nil_append, List.forM_cons, List.forM_append, List.forM_nil, id_map']

/-! ### Reading the bytes back -/

/-- Binding a success runs the rest on its value. -/
theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- `readU8` reads the first byte. -/
theorem readU8_run (b : UInt8) (rest : List UInt8) : readU8.run (b :: rest) = .ok (b, rest) := rfl

/-- `readU32` reads a 32-bit number back from its bytes. -/
theorem readU32_run (x : UInt32) (rest : List UInt8) :
    readU32.run (u32le x ++ rest) = .ok (x, rest) := by
  have h : UInt32.ofNat (x.toUInt8.toNat + 2 ^ 8 * (x >>> 8).toUInt8.toNat +
      2 ^ 16 * (x >>> 16).toUInt8.toNat + 2 ^ 24 * (x >>> 24).toUInt8.toNat) = x := by
    have hx := x.toNat_lt
    have : x.toUInt8.toNat + 2 ^ 8 * (x >>> 8).toUInt8.toNat + 2 ^ 16 * (x >>> 16).toUInt8.toNat +
        2 ^ 24 * (x >>> 24).toUInt8.toNat = x.toNat := by
      simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      omega
    rw [this, UInt32.ofNat_toNat]
  simp only [readU32, u32le, List.cons_append, List.nil_append, StateT.run_bind, readU8_run,
    ok_bind, StateT.run_pure]
  rw [h]
  rfl

/-- The bytes of a 64-bit number are those of its low half, then its high half. -/
theorem u64le_eq (x : UInt64) : u64le x = u32le x.toUInt32 ++ u32le (x >>> 32).toUInt32 := by
  simp only [u64le, u32le, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight,
      UInt64.toNat_shiftRight, UInt64.toNat_toUInt32, Nat.shiftRight_eq_div_pow]
    all_goals omega

/-- `readU64` reads a 64-bit number back from its bytes. -/
theorem readU64_run (x : UInt64) (rest : List UInt8) :
    readU64.run (u64le x ++ rest) = .ok (x, rest) := by
  have h : UInt64.ofNat (x.toUInt32.toNat + 2 ^ 32 * (x >>> 32).toUInt32.toNat) = x := by
    have hx := x.toNat_lt
    have : x.toUInt32.toNat + 2 ^ 32 * (x >>> 32).toUInt32.toNat = x.toNat := by
      simp [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      omega
    rw [this, UInt64.ofNat_toNat]
  rw [u64le_eq, List.append_assoc]
  simp only [readU64, StateT.run_bind, readU32_run, ok_bind, StateT.run_pure]
  rw [h]
  rfl

/-- `readField` reads a number that fits its words back from its bytes. -/
theorem readField_run (limbs n : ℕ) (rest : List UInt8) (h : n < 2 ^ (64 * limbs)) :
    (readField limbs).run (fieldLE n limbs ++ rest) = .ok (n, rest) := by
  induction limbs generalizing n with
  | zero =>
    simp at h
    subst h
    rfl
  | succ l ih =>
    have hhi : n >>> 64 < 2 ^ (64 * l) := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, show 64 + 64 * l = 64 * (l + 1) by omega]
      exact h
    simp only [readField, fieldLE, List.append_assoc, StateT.run_bind, readU64_run, ok_bind,
      ih _ hhi, StateT.run_pure]
    have : n.toUInt64.toNat + 2 ^ 64 * (n >>> 64) = n := by
      rw [Nat.toUInt64_eq]
      simp [Nat.shiftRight_eq_div_pow]
      omega
    rw [this]
    rfl

/-- `readBytes` reads a list back when given its length. -/
theorem readBytes_run (l rest : List UInt8) :
    (readBytes l.length).run (l ++ rest) = .ok (l, rest) := by
  simp [readBytes, StateT.run_bind]
  rfl

/-- `readBytes n` reads a list of length `n` back. -/
theorem readBytes_run' (n : ℕ) (l rest : List UInt8) (h : l.length = n) :
    (readBytes n).run (l ++ rest) = .ok (l, rest) := h ▸ readBytes_run l rest

/-- `readArray` reads a list back after `acc` when `r` reads each element back. -/
theorem readArray_run {α : Type} (r : Reader α) (enc : α → List UInt8) {xs : List α}
    (hr : ∀ x ∈ xs, ∀ rest, r.run (enc x ++ rest) = .ok (x, rest)) (acc : Array α)
    (rest : List UInt8) :
    (readArray r xs.length acc).run ((xs.map enc).flatten ++ rest) =
      .ok (acc ++ xs.toArray, rest) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, readArray, List.map_nil, List.flatten_nil, List.nil_append,
      StateT.run_pure, Array.append_empty]
    rfl
  | cons x xs ih =>
    simp only [List.length_cons, readArray, List.map_cons, List.flatten_cons, List.append_assoc,
      StateT.run_bind, hr x List.mem_cons_self, ok_bind,
      ih (fun y hy ↦ hr y (List.mem_cons_of_mem _ hy))]
    simp only [List.push_append_toArray]

/-- `parseAll` gives what `r` reads when `r` reads every byte. -/
theorem parseAll_of_run {α : Type} {r : Reader α} {bytes : List UInt8} {a : α}
    (h : r.run bytes = .ok (a, [])) : parseAll r bytes = .ok a := by
  simp [parseAll, h, ok_bind]
  rfl

/-- `readFile` reads back the sections of a file whose sizes fit 64 bits. -/
theorem readFile_run (magic : String) (hm : magic.toUTF8.data.toList.length = 4)
    (version : UInt32) (secs : List (UInt32 × List UInt8))
    (hlen : ∀ s ∈ secs, s.2.length < UInt64.size) (n : UInt32) (hn : n.toNat = secs.length)
    (rest : List UInt8) :
    (readFile magic version).run (magic.toUTF8.data.toList ++ (u32le version ++ (u32le n ++
      ((secs.map fun s ↦ sectionLE s.1 s.2.length ++ s.2).flatten ++ rest)))) =
      .ok (secs.toArray, rest) := by
  simp only [readFile, StateT.run_bind, readBytes_run' 4 _ _ hm, ok_bind, ↓reduceIte,
    readU32_run]
  rw [hn, readArray_run _ (fun (s : UInt32 × List UInt8) ↦ sectionLE s.1 s.2.length ++ s.2) ?_
    #[] rest]
  · simp only [List.append_toArray, List.nil_append]
  · intro s hs rest'
    have hs' : s.2.length.toUInt64.toNat = s.2.length := by
      simp [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (hlen s hs)]
    simp only [sectionLE, List.append_assoc, StateT.run_bind, readU32_run, readU64_run, ok_bind,
      hs', readBytes_run, StateT.run_pure]
    rfl

/-- `readSections` reads back sections of known types whose sizes fit 64 bits. -/
theorem readSections_eq (magic : String) (hm : magic.toUTF8.data.toList.length = 4)
    (version : UInt32) (types : List UInt32) (secs : List (UInt32 × List UInt8))
    (hlen : ∀ s ∈ secs, s.2.length < UInt64.size) (n : UInt32) (hn : n.toNat = secs.length)
    (ht : secs.toArray.all (types.contains ·.1) = true) :
    readSections magic version types (magic.toUTF8.data.toList ++ (u32le version ++ (u32le n ++
      (secs.map fun s ↦ sectionLE s.1 s.2.length ++ s.2).flatten))) = .ok secs.toArray := by
  have := readFile_run magic hm version secs hlen n hn []
  rw [List.append_nil] at this
  unfold readSections
  rw [parseAll_of_run this, ok_bind, if_pos ht]
  rfl

/-- `readPrime` reads back a prime of at least 2 and its field size. -/
theorem readPrime_run (n8 : UInt32) (prime : ℕ) (h2 : 2 ≤ prime)
    (hfs : n8.toNat = fieldSizeFor prime) (rest : List UInt8) :
    readPrime.run (u32le n8 ++ (fieldLE prime (n8.toNat / 8) ++ rest)) =
      .ok ((n8, prime), rest) := by
  have hb : prime < 2 ^ (64 * (n8.toNat / 8)) := hfs ▸ lt_fieldSizeFor _
  simp only [readPrime, StateT.run_bind, readU32_run, ok_bind, readField_run _ _ _ hb, h2,
    eq_true hfs, ↓reduceIte, StateT.run_pure]
  rfl

/-- `readHeader` reads back a header that passes the reader's checks. -/
theorem readHeader_run (h : Header) (h2 : 2 ≤ h.prime)
    (hfs : h.fieldElemSize.toNat = fieldSizeFor h.prime)
    (hin : h.nPubOut.toNat + h.nPubIn.toNat + h.nPrvIn.toNat < h.nWires.toNat)
    (rest : List UInt8) : readHeader.run (headerLE h ++ rest) = .ok (h, rest) := by
  simp only [readHeader, headerLE, List.append_assoc, StateT.run_bind, readPrime_run _ _ h2 hfs,
    ok_bind, readU32_run, hin, ↓reduceIte, readU64_run, StateT.run_pure]
  rfl

/-- `readTerms` reads back terms whose wires increase below `nWires` and whose coefficients are
below the prime. -/
theorem readTerms_run (n8 nWires prime : ℕ) {xs : List (UInt32 × ℕ)}
    (hb : ∀ t ∈ xs, t.1.toNat < nWires ∧ t.2 < prime ∧ t.2 < 2 ^ (64 * (n8 / 8)))
    (acc : Array (UInt32 × ℕ))
    (hs : (acc.toList ++ xs).Pairwise (fun a b ↦ a.1.toNat < b.1.toNat)) (rest : List UInt8) :
    (readTerms n8 nWires prime xs.length acc).run ((xs.map (termLE n8)).flatten ++ rest) =
      .ok (acc ++ xs.toArray, rest) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, readTerms, List.map_nil, List.flatten_nil, List.nil_append,
      StateT.run_pure, Array.append_empty]
    rfl
  | cons x xs ih =>
    obtain ⟨hw, hp, hf⟩ := hb x List.mem_cons_self
    simp only [List.length_cons, readTerms, List.map_cons, List.flatten_cons, termLE,
      List.append_assoc, StateT.run_bind, readU32_run, ok_bind, readField_run _ _ _ hf]
    have hrec := ih (fun t ht ↦ hb t (List.mem_cons_of_mem _ ht)) (acc.push x)
      (by simpa only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
        using hs)
    rw [if_pos hw]
    cases hback : acc.back? with
    | none =>
      simp only [hp, ↓reduceIte]
      rw [hrec]
      simp only [List.push_append_toArray]
    | some lc =>
      obtain ⟨last, c⟩ := lc
      have hlast : last.toNat < x.1.toNat := (List.pairwise_append.mp hs).2.2 (last, c)
        (Array.mem_toList_iff.mpr (Array.mem_of_back? hback)) x List.mem_cons_self
      simp only [hlast, hp, ↓reduceIte]
      rw [hrec]
      simp only [List.push_append_toArray]

/-- `readValue` reads back a value below the prime. -/
theorem readValue_run (n8 prime v : ℕ) (hv : v < prime) (hp : prime ≤ 2 ^ (64 * (n8 / 8)))
    (rest : List UInt8) :
    (readValue n8 prime).run (fieldLE v (n8 / 8) ++ rest) = .ok (v, rest) := by
  simp only [readValue, StateT.run_bind, readField_run _ _ _ (lt_of_lt_of_le hv hp), ok_bind, hv,
    ↓reduceIte, StateT.run_pure]
  rfl

end Clap.SoundComplete
