import Clap.SoundComplete.R1CSFile
import Clap.SoundComplete.Stages.RowsToR1CS
import Clap.SoundComplete.Stages.FileBytes
import Clap.SoundComplete.Stages.FileChecks

/-! S8, the files. The values the writers accept, the bytes they emit, and the reader's round
trip. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

variable {p : ℕ}

/-! ### Well formed values -/

/-- Wire ids that increase and stay below `nWires`, with coefficients in `(0, prime)`. -/
def LCWF (nWires prime : ℕ) (terms : Array (UInt32 × ℕ)) : Prop :=
  terms.toList.Pairwise (fun s t ↦ s.1.toNat < t.1.toNat) ∧
    ∀ t ∈ terms, t.1.toNat < nWires ∧ 0 < t.2 ∧ t.2 < prime

/-- Every clause that `validate` checks. -/
structure _root_.Clap.Serialize.R1CSv1.WF (r : R1CSv1) : Prop where
  /-- The prime is at least 2. -/
  prime : 2 ≤ r.header.prime
  /-- The field size is the least one that holds the prime. -/
  fieldSize : r.header.fieldElemSize.toNat = fieldSizeFor r.header.prime
  /-- The inputs fit after ONE. -/
  inputs : r.header.nPubOut.toNat + r.header.nPubIn.toNat + r.header.nPrvIn.toNat <
    r.header.nWires.toNat
  /-- The header counts the constraints. -/
  mConstraints : r.header.mConstraints.toNat = r.constraints.size
  /-- Each wire has one label. -/
  labels : r.wireToLabelMap.size = r.header.nWires.toNat
  /-- ONE has label 0. -/
  labelZero : r.wireToLabelMap[0]? = some 0
  /-- Every label is below `nLabels`. -/
  labelsBelow : ∀ l ∈ r.wireToLabelMap, l < r.header.nLabels
  /-- Each constraint counts its terms. -/
  counts : ∀ c ∈ r.constraints, c.nA.toNat = c.termsA.size ∧ c.nB.toNat = c.termsB.size ∧
    c.nC.toNat = c.termsC.size
  /-- Each linear combination is well formed. -/
  terms : ∀ c ∈ r.constraints, LCWF r.header.nWires.toNat r.header.prime c.termsA ∧
    LCWF r.header.nWires.toNat r.header.prime c.termsB ∧
    LCWF r.header.nWires.toNat r.header.prime c.termsC
  /-- The constraints section fits a 64-bit size. -/
  bytes : r.constraintsByteSize < UInt64.size

/-- Every clause that `Witness.validate` checks. -/
structure _root_.Clap.Serialize.Witness.WF (w : Witness) : Prop where
  /-- The prime is at least 2. -/
  prime : 2 ≤ w.prime
  /-- The field size is the least one that holds the prime. -/
  fieldSize : w.n8.toNat = fieldSizeFor w.prime
  /-- The header counts the values. -/
  size : w.elements.size = w.nVars.toNat
  /-- Every value is below the prime. -/
  values : ∀ v ∈ w.elements, v < w.prime

/-! ### The bytes -/

/-- The constraints section, one constraint after the other. -/
def _root_.Clap.Serialize.R1CSv1.constraintsBytes (r : R1CSv1) : ByteArray :=
  r.constraints.foldl (fun out c ↦ c.pushBytes r.header.fieldElemSize.toNat out) .empty

/-- The label section, one label after the other. -/
def _root_.Clap.Serialize.R1CSv1.labelsBytes (r : R1CSv1) : ByteArray :=
  r.wireToLabelMap.foldl pushU64 .empty

/-- The bytes of the file, the prologue then sections 2, 1 and 3. -/
def _root_.Clap.Serialize.R1CSv1.layout (r : R1CSv1) : ByteArray :=
  prologue "r1cs" 1 3 ++ sectionHeader 2 r.constraintsByteSize ++ r.constraintsBytes ++
    sectionHeader 1 r.header.byteSize ++ r.header.bytes ++
    sectionHeader 3 (8 * r.wireToLabelMap.size) ++ r.labelsBytes

/-- The chunks `encode` emits, in order. -/
def _root_.Clap.Serialize.R1CSv1.chunks (r : R1CSv1) : List ByteArray :=
  (Id.run ((r.encode (m := StateM (List ByteArray)) fun b ↦ modify (·.concat b)).run [])).2

/-- The header section of a witness. -/
def _root_.Clap.Serialize.Witness.headerBytes (w : Witness) : ByteArray :=
  pushU32 (pushField (pushU32 .empty w.n8) w.prime (w.n8.toNat / 8)) w.nVars

/-- The values section, one value after the other. -/
def _root_.Clap.Serialize.Witness.valuesBytes (w : Witness) : ByteArray :=
  w.elements.foldl (fun out v ↦ pushField out v (w.n8.toNat / 8)) .empty

/-- The bytes of the file, the prologue then sections 1 and 2. -/
def _root_.Clap.Serialize.Witness.layout (w : Witness) : ByteArray :=
  prologue "wtns" 2 2 ++ sectionHeader 1 (4 + w.n8.toNat + 4) ++ w.headerBytes ++
    sectionHeader 2 (w.n8.toNat * w.elements.size) ++ w.valuesBytes

/-- The chunks `Witness.encode` emits, in order. -/
def _root_.Clap.Serialize.Witness.chunks (w : Witness) : List ByteArray :=
  (Id.run ((w.encode (m := StateM (List ByteArray)) fun b ↦ modify (·.concat b)).run [])).2

/-! ### The writers -/

/-- The chunks of `encode` are `chunkList`. -/
theorem _root_.Clap.Serialize.R1CSv1.chunks_eq (r : R1CSv1) : r.chunks = r.chunkList := by
  unfold R1CSv1.chunks
  rw [R1CSv1.encode_eq_chunkList, forM_modify_concat]
  rfl

/-- The chunks of `Witness.encode` are `chunkList`. -/
theorem _root_.Clap.Serialize.Witness.chunks_eq (w : Witness) : w.chunks = w.chunkList := by
  unfold Witness.chunks
  rw [Witness.encode_eq_chunkList, forM_modify_concat]
  rfl

/-- `validateLC` passes exactly on well formed linear combinations. -/
theorem validateLC_eq_ok_iff {nWires prime row : ℕ} {name : String}
    {terms : Array (UInt32 × ℕ)} :
    R1CSv1.validateLC nWires prime row name terms = .ok () ↔ LCWF nWires prime terms := by
  refine ⟨fun h ↦ ?_, fun h ↦ validateLC_ok h.1 fun t ht ↦ h.2 t (Array.mem_toList_iff.mp ht)⟩
  unfold R1CSv1.validateLC at h
  dsimp only at h
  rw [← Array.forIn_toList] at h
  obtain ⟨_, h', -⟩ := except_bind_eq_ok.mp h
  clear h
  refine (fun H ↦ ⟨H.2.1, fun t ht ↦ H.1 t (Array.mem_toList_iff.mpr ht)⟩)
    (forIn_last_inv (P := fun t ↦ t.1.toNat < nWires ∧ 0 < t.2 ∧ t.2 < prime) ?_ h')
  clear h'
  rintro ⟨id, v⟩ last s hs
  dsimp only at hs
  repeat' split at hs
  all_goals first
    | (cases hs; done)
    | (cases hs
       exact ⟨⟨‹_›, ‹_›, ‹_›⟩, by simp_all only [Option.mem_def, Option.some.injEq, forall_eq',
         imp_false, IsEmpty.forall_iff, implies_true], rfl⟩)

/-- An R1CS that `validate` passes is well formed. -/
theorem _root_.Clap.Serialize.R1CSv1.validate_wf {r : R1CSv1} (h : r.validate = .ok ()) :
    r.WF := by
  unfold R1CSv1.validate at h
  dsimp only at h
  by_cases h₁ : 2 ≤ r.header.prime
  swap
  · rw [if_neg h₁] at h; cases h
  rw [if_pos h₁] at h
  by_cases h₂ : (r.header.fieldElemSize.toNat == fieldSizeFor r.header.prime) = true
  swap
  · rw [if_neg h₂] at h; cases h
  rw [if_pos h₂] at h
  by_cases h₃ : r.header.nPubOut.toNat + r.header.nPubIn.toNat + r.header.nPrvIn.toNat <
      r.header.nWires.toNat
  swap
  · rw [if_neg h₃] at h; cases h
  rw [if_pos h₃] at h
  by_cases h₄ : (r.header.mConstraints.toNat == r.constraints.size) = true
  swap
  · rw [if_neg h₄] at h; cases h
  rw [if_pos h₄] at h
  by_cases h₅ : (r.wireToLabelMap.size == r.header.nWires.toNat) = true
  swap
  · rw [if_neg h₅] at h; cases h
  rw [if_pos h₅] at h
  by_cases h₆ : (r.wireToLabelMap[0]? == some 0) = true
  swap
  · rw [if_neg h₆] at h; cases h
  rw [if_pos h₆] at h
  obtain ⟨_, hlabels, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, hrows, h⟩ := except_bind_eq_ok.mp h
  have hbytes : r.constraintsByteSize < UInt64.size := by
    by_contra hb
    rw [if_neg hb] at h
    cases h
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hlabels
  have hL := forIn'_inv (P := fun i ↦ ∀ hi : i < r.wireToLabelMap.size,
    r.wireToLabelMap[i] < r.header.nLabels) ?_ hlabels
  rotate_left
  · intro i hi s hs
    split at hs
    · cases hs
      exact ⟨fun _ ↦ ‹_›, rfl⟩
    · cases hs
  rw [← Array.forIn_toList] at hrows
  have hP := forIn_inv (P := fun x : Constraint × ℕ ↦
      (x.1.nA.toNat = x.1.termsA.size ∧ x.1.nB.toNat = x.1.termsB.size ∧
        x.1.nC.toNat = x.1.termsC.size) ∧
      LCWF r.header.nWires.toNat r.header.prime x.1.termsA ∧
      LCWF r.header.nWires.toNat r.header.prime x.1.termsB ∧
      LCWF r.header.nWires.toNat r.header.prime x.1.termsC) ?_ hrows
  rotate_left
  · intro x b s hs
    beta_reduce at hs
    by_cases hc : (x.1.nA.toNat == x.1.termsA.size && x.1.nB.toNat == x.1.termsB.size &&
        x.1.nC.toNat == x.1.termsC.size) = true
    · rw [if_pos hc] at hs
      obtain ⟨_, hA, hs⟩ := except_bind_eq_ok.mp hs
      obtain ⟨_, hB, hs⟩ := except_bind_eq_ok.mp hs
      obtain ⟨_, hC, hs⟩ := except_bind_eq_ok.mp hs
      cases hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨⟨⟨hc.1.1, hc.1.2, hc.2⟩, validateLC_eq_ok_iff.mp hA,
        validateLC_eq_ok_iff.mp hB, validateLC_eq_ok_iff.mp hC⟩, _,
        rfl⟩
    · rw [if_neg hc] at hs
      cases hs
  have hmem : ∀ c ∈ r.constraints, ∃ i, (c, i) ∈ r.constraints.zipIdx.toList := by
    intro c hc
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hc
    exact ⟨i, Array.mem_toList_iff.mpr (by simp [Array.mem_zipIdx_iff_getElem?, hi])⟩
  refine ⟨h₁, by simpa using h₂, h₃, by simpa using h₄, by simpa using h₅, by simpa using h₆,
    fun l hl ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, hbytes⟩
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hl
    refine hL i ?_ hi
    simp only [Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
      List.mem_range'_1, zero_le, zero_add, true_and]
    omega
  · obtain ⟨i, hi⟩ := hmem c hc
    exact (hP _ hi).1
  · obtain ⟨i, hi⟩ := hmem c hc
    exact (hP _ hi).2

/-- `validate` passes a well formed R1CS. -/
theorem _root_.Clap.Serialize.R1CSv1.validate_ok {r : R1CSv1} (hwf : r.WF) :
    r.validate = .ok () := by
  unfold R1CSv1.validate
  dsimp only
  rw [if_pos hwf.prime, if_pos (by simp only [hwf.fieldSize, BEq.rfl]), if_pos hwf.inputs,
    if_pos (by simp only [hwf.mConstraints, BEq.rfl]), if_pos (by simp only [hwf.labels, BEq.rfl]),
    if_pos (by simp only [hwf.labelZero, BEq.rfl])]
  rw [forIn'_range_unit_ok, forIn_array_unit_ok]
  · rw [if_pos hwf.bytes]
    rfl
  · rintro ⟨c, i⟩ hci
    rw [Array.mem_zipIdx_iff_getElem?] at hci
    have hc := Array.mem_of_getElem? hci
    obtain ⟨hnA, hnB, hnC⟩ := hwf.counts c hc
    obtain ⟨wA, wB, wC⟩ := hwf.terms c hc
    simp only [hnA, hnB, hnC, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [validateLC_eq_ok_iff.mpr wA, validateLC_eq_ok_iff.mpr wB, validateLC_eq_ok_iff.mpr wC]
    rfl
  · intro i hi
    rw [if_pos (hwf.labelsBelow _ (Array.getElem_mem _))]
    rfl

/-- A witness that `Witness.validate` passes is well formed. -/
theorem _root_.Clap.Serialize.Witness.validate_wf {w : Witness} (h : w.validate = .ok ()) :
    w.WF := by
  unfold Witness.validate at h
  dsimp only at h
  by_cases h₁ : 2 ≤ w.prime
  swap
  · rw [if_neg h₁] at h; cases h
  rw [if_pos h₁] at h
  by_cases h₂ : (w.n8.toNat == fieldSizeFor w.prime) = true
  swap
  · rw [if_neg h₂] at h; cases h
  rw [if_pos h₂] at h
  by_cases h₃ : (w.elements.size == w.nVars.toNat) = true
  swap
  · rw [if_neg h₃] at h; cases h
  rw [if_pos h₃] at h
  rw [← Array.forIn_toList] at h
  obtain ⟨_, h, -⟩ := except_bind_eq_ok.mp h
  have hP := forIn_inv (P := fun x : ℕ × ℕ ↦ x.1 < w.prime) ?_ h
  · refine ⟨h₁, by simpa using h₂, by simpa using h₃, fun v hv ↦ ?_⟩
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hv
    exact hP (v, i) (Array.mem_toList_iff.mpr (by simp [Array.mem_zipIdx_iff_getElem?, hi]))
  · intro x b s hs
    beta_reduce at hs
    by_cases hc : x.1 < w.prime
    · rw [if_pos hc] at hs
      cases hs
      exact ⟨hc, _, rfl⟩
    · rw [if_neg hc] at hs
      cases hs

/-- `Witness.validate` passes a well formed witness. -/
theorem _root_.Clap.Serialize.Witness.validate_ok {w : Witness} (hwf : w.WF) :
    w.validate = .ok () := by
  unfold Witness.validate
  dsimp only
  rw [if_pos hwf.prime, if_pos (by simp only [hwf.fieldSize, BEq.rfl]),
    if_pos (by simp only [hwf.size, BEq.rfl])]
  rw [forIn_array_unit_ok]
  · rfl
  · rintro ⟨v, i⟩ hvi
    rw [Array.mem_zipIdx_iff_getElem?] at hvi
    rw [if_pos (hwf.values v (Array.mem_of_getElem? hvi))]
    rfl

/-- In any lawful monad `encode` emits its chunks. -/
theorem _root_.Clap.Serialize.R1CSv1.encode_eq_forM {m : Type → Type} [Monad m] [LawfulMonad m]
    (r : R1CSv1) (emit : ByteArray → m Unit) : r.encode emit = r.chunks.forM emit := by
  rw [R1CSv1.chunks_eq, R1CSv1.encode_eq_chunkList]

/-- The chunks make up the layout. -/
theorem _root_.Clap.Serialize.R1CSv1.chunks_append (r : R1CSv1) :
    r.chunks.foldl (· ++ ·) ByteArray.empty = r.layout := by
  rw [R1CSv1.chunks_eq]
  unfold R1CSv1.chunkList R1CSv1.layout R1CSv1.constraintsBytes R1CSv1.labelsBytes
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [flush_append _ fun a b c ↦ pushBytes_append _ a b c]
  simp only [Array.foldl_toList, ByteArray.empty_append]
  rfl

/-- In any lawful monad `Witness.encode` emits its chunks. -/
theorem _root_.Clap.Serialize.Witness.encode_eq_forM {m : Type → Type} [Monad m]
    [LawfulMonad m] (w : Witness) (emit : ByteArray → m Unit) :
    w.encode emit = w.chunks.forM emit := by
  rw [Witness.chunks_eq, Witness.encode_eq_chunkList]

/-- The chunks make up the layout. -/
theorem _root_.Clap.Serialize.Witness.chunks_append (w : Witness) :
    w.chunks.foldl (· ++ ·) ByteArray.empty = w.layout := by
  rw [Witness.chunks_eq]
  unfold Witness.chunkList Witness.layout Witness.headerBytes Witness.valuesBytes
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [flush_append _ fun a b v ↦ pushField_append a b v _]
  simp only [Array.foldl_toList, ByteArray.empty_append]
  rfl

/-- `validate` passes exactly on well formed values. -/
theorem _root_.Clap.Serialize.R1CSv1.validate_eq_ok_iff {r : R1CSv1} :
    r.validate = .ok () ↔ r.WF := by
  exact ⟨R1CSv1.validate_wf, R1CSv1.validate_ok⟩

/-- `Witness.validate` passes exactly on well formed values. -/
theorem _root_.Clap.Serialize.Witness.validate_eq_ok_iff {w : Witness} :
    w.validate = .ok () ↔ w.WF := by
  exact ⟨Witness.validate_wf, Witness.validate_ok⟩

/-- Appending each chunk to a buffer appends them all. -/
theorem forM_modify_append (l : List ByteArray) (acc : ByteArray) :
    (l.forM (m := StateM ByteArray) fun b ↦ modify (·.append b)).run acc =
      pure ((), l.foldl (· ++ ·) acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    simp only [List.forM, StateT.run_bind, StateT.run_modify, pure_bind, ih, List.foldl_cons]
    rfl

/-- A well formed R1CS has its layout as its bytes. -/
theorem _root_.Clap.Serialize.R1CSv1.toBytes_eq {r : R1CSv1} (hwf : r.WF) :
    r.toBytes = .ok r.layout := by
  unfold R1CSv1.toBytes
  rw [R1CSv1.validate_eq_ok_iff.mpr hwf, R1CSv1.encode_eq_forM, forM_modify_append,
    R1CSv1.chunks_append]
  rfl

/-- A well formed witness has its layout as its bytes. -/
theorem _root_.Clap.Serialize.Witness.toBytes_eq {w : Witness} (hwf : w.WF) :
    w.toBytes = .ok w.layout := by
  unfold Witness.toBytes
  rw [Witness.validate_eq_ok_iff.mpr hwf, Witness.encode_eq_forM, forM_modify_append,
    Witness.chunks_append]
  rfl

/-! ### The readers -/

/-- `readLC` reads back a well formed linear combination whose size fits 32 bits. -/
theorem readLC_run (n8 nWires prime : ℕ) (terms : Array (UInt32 × ℕ))
    (hsize : terms.size < UInt32.size) (hwf : LCWF nWires prime terms)
    (hp : prime ≤ 2 ^ (64 * (n8 / 8))) (rest : List UInt8) :
    (readLC n8 nWires prime).run (lcLE n8 terms ++ rest) =
      .ok ((terms.size.toUInt32, terms), rest) := by
  have hn : terms.size.toUInt32.toNat = terms.toList.length := by
    simp [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' hsize]
  have hb : ∀ t ∈ terms.toList, t.1.toNat < nWires ∧ t.2 < prime ∧ t.2 < 2 ^ (64 * (n8 / 8)) :=
    fun t ht ↦ by
      obtain ⟨h₁, -, h₃⟩ := hwf.2 t (Array.mem_toList_iff.mp ht)
      exact ⟨h₁, h₃, lt_of_lt_of_le h₃ hp⟩
  simp only [readLC, lcLE, List.append_assoc, StateT.run_bind, readU32_run, ok_bind, hn,
    readTerms_run n8 nWires prime hb #[] (by simpa only [List.nil_append] using hwf.1),
    StateT.run_pure]
  simp only [Nat.toUInt32_eq, Array.toArray_toList, Array.empty_append]
  rfl

/-- `readConstraint` reads back a constraint that counts its terms and has well formed linear
combinations. -/
theorem readConstraint_run (n8 nWires prime : ℕ) (c : Constraint)
    (hc : c.nA.toNat = c.termsA.size ∧ c.nB.toNat = c.termsB.size ∧ c.nC.toNat = c.termsC.size)
    (hwf : LCWF nWires prime c.termsA ∧ LCWF nWires prime c.termsB ∧ LCWF nWires prime c.termsC)
    (hp : prime ≤ 2 ^ (64 * (n8 / 8))) (rest : List UInt8) :
    (readConstraint n8 nWires prime).run (constraintLE n8 c ++ rest) = .ok (c, rest) := by
  have hsz : ∀ (n : UInt32) (terms : Array (UInt32 × ℕ)), n.toNat = terms.size →
      terms.size < UInt32.size ∧ terms.size.toUInt32 = n := by
    intro n terms h
    refine ⟨h ▸ n.toNat_lt, ?_⟩
    rw [← h, Nat.toUInt32_eq, UInt32.ofNat_toNat]
  obtain ⟨hA, hA'⟩ := hsz _ _ hc.1
  obtain ⟨hB, hB'⟩ := hsz _ _ hc.2.1
  obtain ⟨hC, hC'⟩ := hsz _ _ hc.2.2
  simp only [readConstraint, constraintLE, List.append_assoc, StateT.run_bind,
    readLC_run n8 nWires prime c.termsA hA hwf.1 hp,
    readLC_run n8 nWires prime c.termsB hB hwf.2.1 hp,
    readLC_run n8 nWires prime c.termsC hC hwf.2.2 hp, ok_bind, StateT.run_pure, hA', hB', hC']
  rfl

/-- The reader reads a well formed R1CS back from its layout. -/
theorem readR1CS_layout {r : R1CSv1} (hwf : r.WF) : readR1CS r.layout = .ok r := by
  have hfs8 : 8 ∣ r.header.fieldElemSize.toNat := hwf.fieldSize ▸ dvd_fieldSizeFor _
  have hbound : r.header.prime < 2 ^ (64 * (r.header.fieldElemSize.toNat / 8)) :=
    hwf.fieldSize ▸ lt_fieldSizeFor _
  have hcl : ((r.constraints.toList.map (constraintLE r.header.fieldElemSize.toNat)).flatten).length
      = r.constraintsByteSize := by
    have := length_constraints hfs8 r.constraints.toList 0
    rw [Nat.zero_add] at this
    rw [this, Array.foldl_toList]
    rfl
  have hml : ((r.wireToLabelMap.toList.map u64le).flatten).length = 8 * r.wireToLabelMap.size := by
    rw [length_labels, Array.length_toList]
  have henc : r.layout.data.toList = "r1cs".toUTF8.data.toList ++ (u32le 1 ++ (u32le 3 ++
      ([(2, (r.constraints.toList.map (constraintLE r.header.fieldElemSize.toNat)).flatten),
        (1, headerLE r.header), (3, (r.wireToLabelMap.toList.map u64le).flatten)].map
        fun (s : UInt32 × List UInt8) ↦ sectionLE s.1 s.2.length ++ s.2).flatten)) := by
    simp only [R1CSv1.layout, R1CSv1.constraintsBytes, R1CSv1.labelsBytes,
      ByteArray.toList_data_append, prologue_data, sectionHeader_data, header_bytes_data,
      ← Array.foldl_toList, foldl_pushBytes_data, foldl_pushU64_data, ByteArray.data_empty,
      Array.toList_empty, List.nil_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, hcl, length_headerLE hfs8, hml, List.append_assoc]
  unfold readR1CS
  rw [henc, readSections_eq "r1cs" (by decide) 1 [1, 2, 3] _ ?_ 3 rfl (by simp), ok_bind]
  · have hheader : parseAll readHeader (headerLE r.header) = .ok r.header := by
      have := readHeader_run r.header hwf.prime hwf.fieldSize hwf.inputs []
      rw [List.append_nil] at this
      exact parseAll_of_run this
    have hcons : parseAll (readArray (readConstraint r.header.fieldElemSize.toNat
        r.header.nWires.toNat r.header.prime) r.header.mConstraints.toNat #[])
        ((r.constraints.toList.map (constraintLE r.header.fieldElemSize.toNat)).flatten) =
        .ok r.constraints := by
      have := readArray_run (readConstraint r.header.fieldElemSize.toNat r.header.nWires.toNat
        r.header.prime) (constraintLE r.header.fieldElemSize.toNat) (xs := r.constraints.toList)
        (fun c hc rest ↦ readConstraint_run _ _ _ c (hwf.counts c (Array.mem_toList_iff.mp hc))
          (hwf.terms c (Array.mem_toList_iff.mp hc)) hbound.le rest) #[] []
      rw [List.append_nil, Array.length_toList, ← hwf.mConstraints] at this
      rw [parseAll_of_run this]
      simp only [Array.toArray_toList, Array.empty_append]
    have hlabels : parseAll (readArray readU64 r.header.nWires.toNat #[])
        ((r.wireToLabelMap.toList.map u64le).flatten) = .ok r.wireToLabelMap := by
      have := readArray_run readU64 u64le (xs := r.wireToLabelMap.toList)
        (fun x _ rest ↦ readU64_run x rest) #[] []
      rw [List.append_nil, Array.length_toList, hwf.labels] at this
      rw [parseAll_of_run this]
      simp only [Array.toArray_toList, Array.empty_append]
    rw [show sectionOf #[(2, (r.constraints.toList.map
        (constraintLE r.header.fieldElemSize.toNat)).flatten), (1, headerLE r.header),
        (3, (r.wireToLabelMap.toList.map u64le).flatten)] 1 = .ok (headerLE r.header) from rfl,
      ok_bind, hheader, ok_bind]
    rw [show sectionOf #[(2, (r.constraints.toList.map
        (constraintLE r.header.fieldElemSize.toNat)).flatten), (1, headerLE r.header),
        (3, (r.wireToLabelMap.toList.map u64le).flatten)] 2 =
        .ok (r.constraints.toList.map (constraintLE r.header.fieldElemSize.toNat)).flatten
        from rfl, ok_bind, hcons, ok_bind]
    rw [show sectionOf #[(2, (r.constraints.toList.map
        (constraintLE r.header.fieldElemSize.toNat)).flatten), (1, headerLE r.header),
        (3, (r.wireToLabelMap.toList.map u64le).flatten)] 3 =
        .ok (r.wireToLabelMap.toList.map u64le).flatten from rfl, ok_bind, hlabels, ok_bind]
    rfl
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · rw [hcl]; exact hwf.bytes
    · rw [length_headerLE hfs8]
      simp only [Header.byteSize, UInt64.size]
      have := r.header.fieldElemSize.toNat_lt
      omega
    · rw [hml, hwf.labels]
      have := r.header.nWires.toNat_lt
      simp only [UInt64.size]
      omega

/-- The reader reads a well formed witness back from its layout. -/
theorem readWtns_layout {w : Witness} (hwf : w.WF) : readWtns w.layout = .ok w := by
  have hfs8 : 8 ∣ w.n8.toNat := hwf.fieldSize ▸ dvd_fieldSizeFor _
  have hbound : w.prime < 2 ^ (64 * (w.n8.toNat / 8)) := hwf.fieldSize ▸ lt_fieldSizeFor _
  have hhl : (u32le w.n8 ++ (fieldLE w.prime (w.n8.toNat / 8) ++ u32le w.nVars)).length =
      4 + w.n8.toNat + 4 := by
    obtain ⟨k, hk⟩ := hfs8
    simp only [List.length_append, length_u32le, length_fieldLE, hk]
    omega
  have hel : ((w.elements.toList.map fun v ↦ fieldLE v (w.n8.toNat / 8)).flatten).length =
      w.n8.toNat * w.elements.size := by
    obtain ⟨k, hk⟩ := hfs8
    simp only [List.length_flatten, List.map_map]
    rw [show (List.length ∘ fun v ↦ fieldLE v (w.n8.toNat / 8)) = fun _ ↦ 8 * (w.n8.toNat / 8)
      from funext fun v ↦ length_fieldLE v _, sum_map_const, Array.length_toList, hk]
    rw [show 8 * k / 8 = k by omega, Nat.mul_comm]
  have henc : w.layout.data.toList = "wtns".toUTF8.data.toList ++ (u32le 2 ++ (u32le 2 ++
      ([(1, u32le w.n8 ++ (fieldLE w.prime (w.n8.toNat / 8) ++ u32le w.nVars)),
        (2, (w.elements.toList.map fun v ↦ fieldLE v (w.n8.toNat / 8)).flatten)].map
        fun (s : UInt32 × List UInt8) ↦ sectionLE s.1 s.2.length ++ s.2).flatten)) := by
    simp only [Witness.layout, Witness.headerBytes, Witness.valuesBytes,
      ByteArray.toList_data_append, prologue_data, sectionHeader_data, pushU32_data,
      pushField_data, ← Array.foldl_toList, foldl_pushField_data, ByteArray.data_empty,
      Array.toList_empty, List.nil_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, hhl, hel, List.append_assoc]
  unfold readWtns
  rw [henc, readSections_eq "wtns" (by decide) 2 [1, 2] _ ?_ 2 rfl (by simp), ok_bind]
  · have hhead : parseAll (do
        let (n8, prime) ← readPrime
        return (n8, prime, ← readU32)) (u32le w.n8 ++ (fieldLE w.prime (w.n8.toNat / 8) ++
          u32le w.nVars)) = .ok (w.n8, w.prime, w.nVars) := by
      apply parseAll_of_run
      rw [← List.append_nil (u32le w.nVars)]
      simp only [StateT.run_bind, readPrime_run _ _ hwf.prime hwf.fieldSize, ok_bind, readU32_run,
        StateT.run_pure]
      rfl
    have hvals : parseAll (readArray (readValue w.n8.toNat w.prime) w.nVars.toNat #[])
        ((w.elements.toList.map fun v ↦ fieldLE v (w.n8.toNat / 8)).flatten) = .ok w.elements := by
      have := readArray_run (readValue w.n8.toNat w.prime) (fun v ↦ fieldLE v (w.n8.toNat / 8))
        (xs := w.elements.toList)
        (fun v hv rest ↦ readValue_run _ _ v (hwf.values v (Array.mem_toList_iff.mp hv))
          hbound.le rest) #[] []
      rw [List.append_nil, Array.length_toList, hwf.size] at this
      rw [parseAll_of_run this]
      simp only [Array.toArray_toList, Array.empty_append]
    rw [show sectionOf #[(1, u32le w.n8 ++ (fieldLE w.prime (w.n8.toNat / 8) ++ u32le w.nVars)),
        (2, (w.elements.toList.map fun v ↦ fieldLE v (w.n8.toNat / 8)).flatten)] 1 =
        .ok (u32le w.n8 ++ (fieldLE w.prime (w.n8.toNat / 8) ++ u32le w.nVars)) from rfl, ok_bind,
      hhead, ok_bind]
    dsimp only
    rw [show sectionOf #[(1, u32le w.n8 ++ (fieldLE w.prime (w.n8.toNat / 8) ++ u32le w.nVars)),
        (2, (w.elements.toList.map fun v ↦ fieldLE v (w.n8.toNat / 8)).flatten)] 2 =
        .ok (w.elements.toList.map fun v ↦ fieldLE v (w.n8.toNat / 8)).flatten from rfl, ok_bind,
      hvals, ok_bind]
    rfl
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have h8 := w.n8.toNat_lt
    have hn := w.nVars.toNat_lt
    rcases hs with rfl | rfl
    · rw [hhl]; simp only [UInt64.size]; omega
    · rw [hel, hwf.size]
      simp only [UInt64.size]
      have : w.n8.toNat * w.nVars.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h8 hn
      omega

/-! ### The compiler's output is well formed -/

/-- `coefficientsToTerms` of a form canonical over `n` gives well formed terms. -/
theorem lcWF_of_canonical [Fact p.Prime] {n : ℕ} {a : Coefficients p}
    {terms : Array (UInt32 × ℕ)} (ha : CanonicalOver n a) (h : coefficientsToTerms a = .ok terms) :
    LCWF n p terms := by
  obtain ⟨hl, hlt⟩ := coefficientsToTerms_ok h
  have hid : ∀ y ∈ a, (UInt32.ofNat y.1).toNat = y.1 := fun y hy ↦
    UInt32.toNat_ofNat_of_lt' (hlt y hy)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [hl, List.pairwise_map]
    exact (List.Pairwise.and_mem.mp ha.1).imp fun {x y} ⟨hx, hy, hxy⟩ ↦ by
      rw [hid x hx, hid y hy]; exact hxy
  · rw [← Array.mem_toList_iff, hl, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hlt', hne⟩ := ha.2 y hy
    exact ⟨by rw [hid y hy]; exact hlt', (ZMod.val_pos).mpr hne, ZMod.val_lt _⟩

/-- The R1CS of rows canonical over its wires is well formed when the inputs fit after ONE and the
labels keep ONE first and stay below `nLabels`. -/
theorem rowsToR1CS_wf [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r)
    (hrows : ∀ q ∈ rows, CanonicalOver numWires q.A ∧ CanonicalOver numWires q.B ∧
      CanonicalOver numWires q.C)
    (hin : nPub + nPrv < numWires) (h0 : label 0 = 0) (hlabel : ∀ j < numWires, label j < nLabels)
    (hn : nLabels < UInt64.size) : r.WF := by
  obtain ⟨hW, hP, hV, hcs, hp, hout, hw, hpub, hprv, hmap⟩ := rowsToR1CS_ok h
  obtain ⟨hfs32, hfs, hm32, hm, hnl, hbytes⟩ := rowsToR1CS_sizes h
  obtain ⟨hsize, hspec⟩ := rowsToConstraints_ok rows 0 _ r.constraints hcs rfl
    (fun j c h ↦ by simp at h) (Nat.zero_le _)
  have hwires : r.header.nWires.toNat = numWires := by rw [hw, UInt32.toNat_ofNat_of_lt' hW]
  have hlabels : r.wireToLabelMap = Array.ofFn fun i : Fin numWires ↦ UInt64.ofNat (label i) := by
    rw [hmap, Serialize.arrayOfFn_eq]
    rfl
  have hrow : ∀ c ∈ r.constraints, ∃ q ∈ rows, quadraticToConstraint q = .ok c := by
    intro c hc
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hc
    obtain ⟨q, hq, hqc⟩ := hspec j c hj
    exact ⟨q, Array.mem_of_getElem? hq, hqc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, hbytes⟩
  · rw [hp]
    exact (Fact.out : p.Prime).two_le
  · rw [hfs, hp, UInt32.toNat_ofNat_of_lt' hfs32]
  · rw [hout, hpub, hprv, hwires, UInt32.toNat_ofNat_of_lt' hP, UInt32.toNat_ofNat_of_lt' hV]
    simpa only [UInt32.toNat_zero, zero_add] using hin
  · rw [hm, UInt32.toNat_ofNat_of_lt' hm32, hsize]
  · rw [hlabels, Array.size_ofFn, hwires]
  · rw [hlabels, Array.getElem?_ofFn, dif_pos (by omega)]
    simp only [h0, UInt64.reduceOfNat]
  · intro l hl
    rw [hlabels, Array.mem_ofFn] at hl
    obtain ⟨⟨i, hi⟩, rfl⟩ := hl
    have hli := hlabel i hi
    rw [hnl, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (lt_trans hli hn),
      UInt64.toNat_ofNat_of_lt' hn]
    exact hli
  · obtain ⟨q, -, hqc⟩ := hrow c hc
    exact quadraticToConstraint_counts hqc
  · obtain ⟨q, hq, hqc⟩ := hrow c hc
    obtain ⟨hA, hB, hC⟩ := quadraticToConstraint_ok hqc
    obtain ⟨cA, cB, cC⟩ := hrows q hq
    rw [hwires, hp]
    exact ⟨lcWF_of_canonical cA hA, lcWF_of_canonical cB hB, lcWF_of_canonical cC hC⟩

/-- The witness of a well formed R1CS over `p` is well formed, has the R1CS's header, and starts
with ONE. -/
theorem toWtns_wf [Fact p.Prime] {r : R1CSv1} {numVars : ℕ} {T : Array (ZMod p)} {wt : Witness}
    (h : Compilation.toWtns ⟨r, numVars⟩ T = .ok wt) (hwf : r.WF) (hp : r.header.prime = p) :
    wt.WF ∧ wt.prime = r.header.prime ∧ wt.n8 = r.header.fieldElemSize ∧
      wt.nVars = r.header.nWires ∧ wt.elements[0]? = some 1 := by
  unfold Compilation.toWtns at h
  dsimp only at h
  split at h
  · cases h
  cases h
  have hp2 := (Fact.out : p.Prime).two_le
  have hsize0 : 0 < r.wireToLabelMap.size := by
    have := hwf.inputs
    rw [hwf.labels]
    omega
  have hzero : r.wireToLabelMap[0]! = 0 := by
    have := hwf.labelZero
    rw [Array.getElem?_eq_getElem hsize0, Option.some.injEq] at this
    rw [getElem!_pos r.wireToLabelMap 0 hsize0, this]
  refine ⟨⟨hp2, ?_, ?_, fun v hv ↦ ?_⟩, hp.symm, rfl, rfl, ?_⟩
  · show r.header.fieldElemSize.toNat = fieldSizeFor p
    rw [hwf.fieldSize, hp]
  · show (Serialize.arrayOfFn _ _).size = r.header.nWires.toNat
    rw [Serialize.arrayOfFn_eq, Array.size_ofFn, hwf.labels]
  · rw [Serialize.arrayOfFn_eq, Array.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    show _ < p
    split
    · omega
    · cases T[r.wireToLabelMap[(i : ℕ)]!.toNat - 1]? with
      | none =>
        simp only [Option.map_none, Option.getD_none]
        omega
      | some x => exact ZMod.val_lt x
  · show (Serialize.arrayOfFn _ _)[0]? = some 1
    rw [Serialize.arrayOfFn_eq, Array.getElem?_ofFn, dif_pos hsize0]
    simp only [hzero, UInt64.toNat_zero, ↓reduceIte]

end Clap.SoundComplete
