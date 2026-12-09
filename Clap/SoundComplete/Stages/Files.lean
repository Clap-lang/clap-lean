import Clap.SoundComplete.R1CSFile
import Clap.SoundComplete.Stages.RowsToR1CS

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

/-- In any lawful monad `encode` emits its chunks. -/
theorem _root_.Clap.Serialize.R1CSv1.encode_eq_forM {m : Type → Type} [Monad m] [LawfulMonad m]
    (r : R1CSv1) (emit : ByteArray → m Unit) : r.encode emit = r.chunks.forM emit := by
  sorry

/-- The chunks make up the layout. -/
theorem _root_.Clap.Serialize.R1CSv1.chunks_append (r : R1CSv1) :
    r.chunks.foldl (· ++ ·) ByteArray.empty = r.layout := by
  sorry

/-- In any lawful monad `Witness.encode` emits its chunks. -/
theorem _root_.Clap.Serialize.Witness.encode_eq_forM {m : Type → Type} [Monad m]
    [LawfulMonad m] (w : Witness) (emit : ByteArray → m Unit) :
    w.encode emit = w.chunks.forM emit := by
  sorry

/-- The chunks make up the layout. -/
theorem _root_.Clap.Serialize.Witness.chunks_append (w : Witness) :
    w.chunks.foldl (· ++ ·) ByteArray.empty = w.layout := by
  sorry

/-- `validate` passes exactly on well formed values. -/
theorem _root_.Clap.Serialize.R1CSv1.validate_eq_ok_iff {r : R1CSv1} :
    r.validate = .ok () ↔ r.WF := by
  sorry

/-- `Witness.validate` passes exactly on well formed values. -/
theorem _root_.Clap.Serialize.Witness.validate_eq_ok_iff {w : Witness} :
    w.validate = .ok () ↔ w.WF := by
  sorry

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

/-- The reader reads a well formed R1CS back from its layout. -/
theorem readR1CS_layout {r : R1CSv1} (hwf : r.WF) : readR1CS r.layout = .ok r := by
  sorry

/-- The reader reads a well formed witness back from its layout. -/
theorem readWtns_layout {w : Witness} (hwf : w.WF) : readWtns w.layout = .ok w := by
  sorry

/-! ### The compiler's output is well formed -/

/-- The R1CS of rows canonical over its wires is well formed when the inputs fit after ONE and the
labels keep ONE first and stay below `nLabels`. -/
theorem rowsToR1CS_wf [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r)
    (hrows : ∀ q ∈ rows, CanonicalOver numWires q.A ∧ CanonicalOver numWires q.B ∧
      CanonicalOver numWires q.C)
    (hin : nPub + nPrv < numWires) (h0 : label 0 = 0) (hlabel : ∀ j < numWires, label j < nLabels)
    (hn : nLabels < UInt64.size) : r.WF := by
  sorry

/-- The witness of a well formed R1CS over `p` is well formed, has the R1CS's header, and starts
with ONE. -/
theorem toWtns_wf [Fact p.Prime] {r : R1CSv1} {numVars : ℕ} {T : Array (ZMod p)} {wt : Witness}
    (h : Compilation.toWtns ⟨r, numVars⟩ T = .ok wt) (hwf : r.WF) (hp : r.header.prime = p) :
    wt.WF ∧ wt.prime = r.header.prime ∧ wt.n8 = r.header.fieldElemSize ∧
      wt.nVars = r.header.nWires ∧ wt.elements[0]? = some 1 := by
  sorry

end Clap.SoundComplete
