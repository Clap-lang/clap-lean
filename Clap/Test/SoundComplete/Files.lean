import Clap.SoundComplete.Files
import Clap.Test.SoundComplete.Compile

/-! Bool mirrors of the file layer, the circom-made fixtures through the readers, round trips, one
rejection for each check of the readers, the hypotheses of every new statement on one example, and
B1's exhaustive checks through the bytes. -/

namespace Clap.Test.SoundComplete.Files

open Clap.SoundComplete Clap.Serialize Clap.ConstraintSystem Clap.Test.SoundComplete
open Clap.Test.SoundComplete.R1CS Clap.Test.SoundComplete.Compile Clap.Test.R1CS.Pipeline
open HashConsM

variable {p : ℕ}

/-! ### Mirrors -/

/-- `LCWF`, as a Bool. -/
def lcWFB (nWires prime : ℕ) (terms : Array (UInt32 × ℕ)) : Bool :=
  decide (terms.toList.Pairwise fun s t ↦ s.1.toNat < t.1.toNat) &&
    decide (∀ t ∈ terms.toList, t.1.toNat < nWires ∧ 0 < t.2 ∧ t.2 < prime)

theorem lcWFB_iff {nWires prime : ℕ} {terms : Array (UInt32 × ℕ)} :
    lcWFB nWires prime terms = true ↔ LCWF nWires prime terms := by
  simp only [lcWFB, LCWF, Bool.and_eq_true, decide_eq_true_eq, Array.mem_def]

/-- The counts and the linear combinations of a constraint, as a Bool. -/
def rowWFB (nWires prime : ℕ) (c : Constraint) : Bool :=
  (c.nA.toNat == c.termsA.size && c.nB.toNat == c.termsB.size && c.nC.toNat == c.termsC.size) &&
    (lcWFB nWires prime c.termsA && lcWFB nWires prime c.termsB && lcWFB nWires prime c.termsC)

theorem rowWFB_iff {nWires prime : ℕ} {c : Constraint} :
    rowWFB nWires prime c = true ↔
      (c.nA.toNat = c.termsA.size ∧ c.nB.toNat = c.termsB.size ∧ c.nC.toNat = c.termsC.size) ∧
        LCWF nWires prime c.termsA ∧ LCWF nWires prime c.termsB ∧ LCWF nWires prime c.termsC := by
  simp only [rowWFB, Bool.and_eq_true, beq_iff_eq, lcWFB_iff, and_assoc]

/-- `R1CSv1.WF`, clause by clause. -/
def wfB (r : R1CSv1) : Bool :=
  let h := r.header
  decide (2 ≤ h.prime) && decide (h.fieldElemSize.toNat = fieldSizeFor h.prime) &&
    decide (h.nPubOut.toNat + h.nPubIn.toNat + h.nPrvIn.toNat < h.nWires.toNat) &&
    decide (h.mConstraints.toNat = r.constraints.size) &&
    decide (r.wireToLabelMap.size = h.nWires.toNat) && decide (r.wireToLabelMap[0]? = some 0) &&
    Opt.foldRange 0 r.wireToLabelMap.size true
      (fun ok i ↦ ok && decide (r.wireToLabelMap[i]! < h.nLabels)) &&
    Opt.foldRange 0 r.constraints.size true
      (fun ok j ↦ ok && rowWFB h.nWires.toNat h.prime r.constraints[j]!) &&
    decide (r.constraintsByteSize < UInt64.size)

theorem wfB_iff {r : R1CSv1} : wfB r = true ↔ r.WF := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, foldRange_and_iff, Nat.zero_le,
    true_implies, rowWFB_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, fun l hl ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, h₉⟩
    · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hl
      have := h₇ i hi
      rwa [getElem!_pos r.wireToLabelMap i hi] at this
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
      have := h₈ j hj
      rw [getElem!_pos r.constraints j hj] at this
      exact this.1
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
      have := h₈ j hj
      rw [getElem!_pos r.constraints j hj] at this
      exact this.2
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, fun i hi ↦ ?_⟩, fun j hj ↦ ?_⟩, h₁₀⟩
    · rw [getElem!_pos r.wireToLabelMap i hi]
      exact h₇ _ (Array.getElem_mem hi)
    · rw [getElem!_pos r.constraints j hj]
      exact ⟨h₈ _ (Array.getElem_mem hj), h₉ _ (Array.getElem_mem hj)⟩

/-- `Witness.WF`, clause by clause. -/
def witnessWFB (w : Witness) : Bool :=
  decide (2 ≤ w.prime) && decide (w.n8.toNat = fieldSizeFor w.prime) &&
    decide (w.elements.size = w.nVars.toNat) &&
    Opt.foldRange 0 w.elements.size true (fun ok i ↦ ok && decide (w.elements[i]! < w.prime))

theorem witnessWFB_iff {w : Witness} : witnessWFB w = true ↔ w.WF := by
  simp only [witnessWFB, Bool.and_eq_true, decide_eq_true_eq, foldRange_and_iff, Nat.zero_le,
    true_implies]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    refine ⟨h₁, h₂, h₃, fun v hv ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    have := h₄ i hi
    rwa [getElem!_pos w.elements i hi] at this
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨⟨h₁, h₂⟩, h₃⟩, fun i hi ↦ ?_⟩
    rw [getElem!_pos w.elements i hi]
    exact h₄ _ (Array.getElem_mem hi)

/-- `Sat` on what the reader read, or false. -/
def satOf (read : Except String R1CSv1) (w : ℕ → ZMod p) : Bool :=
  match read with
  | .ok r => satB r w
  | .error _ => false

/-- `FileSat`, through `satB`. -/
def fileSatB (bytes : ByteArray) (w : ℕ → ZMod p) : Bool := satOf (readR1CS bytes) w

theorem fileSatB_iff {bytes : ByteArray} {w : ℕ → ZMod p} :
    fileSatB bytes w = true ↔ FileSat p bytes w := by
  unfold fileSatB satOf FileSat
  cases readR1CS bytes with
  | error e => simp
  | ok r => simp [satB_iff]

/-- `FileWitness`, through `satB`. -/
def fileWitnessB (p : ℕ) (r1csBytes wtnsBytes : ByteArray) : Bool :=
  match readR1CS r1csBytes, readWtns wtnsBytes with
  | .ok r, .ok wt => wt.prime == r.header.prime && wt.nVars == r.header.nWires &&
      satB r (wireValue p wt)
  | _, _ => false

theorem fileWitnessB_iff {r1csBytes wtnsBytes : ByteArray} :
    fileWitnessB p r1csBytes wtnsBytes = true ↔ FileWitness p r1csBytes wtnsBytes := by
  unfold fileWitnessB FileWitness
  cases readR1CS r1csBytes <;> cases readWtns wtnsBytes <;> simp [satB_iff, and_assoc]
  exact fun _ _ ↦ Iff.rfl

/-! ### The circom-made fixtures -/

/-- The scalar field prime of BN254. -/
def bn254Prime : ℕ :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- The R1CS that circom writes for isZero. -/
def isZeroR1CS : R1CSv1 :=
  ⟨⟨32, bn254Prime, 4, 1, 0, 1, 4, 2⟩,
    #[⟨1, 1, 2, #[(2, 1)], #[(3, 1)], #[(0, 1), (1, bn254Prime - 1)]⟩,
      ⟨1, 1, 0, #[(2, 1)], #[(1, 1)], #[]⟩], #[0, 1, 2, 3], (), ()⟩

/-- The R1CS that circom writes for a product. -/
def mulR1CS : R1CSv1 :=
  ⟨⟨32, bn254Prime, 4, 1, 0, 2, 4, 1⟩,
    #[⟨1, 1, 1, #[(2, bn254Prime - 1)], #[(3, 1)], #[(1, bn254Prime - 1)]⟩], #[0, 1, 2, 3], (),
    ()⟩

/-- The witness that snarkjs computes for the product. -/
def mulWtns : Witness := ⟨32, bn254Prime, 4, #[1, 6, 2, 3]⟩

/-- The writers write the fixtures byte for byte, the readers read them as their values, and the
product's files satisfy `FileWitness`. -/
def fixturesRead : IO Bool := do
  let isZero ← IO.FS.readBinFile "Clap/Compiler/Serialize/isZero.r1cs"
  let mul ← IO.FS.readBinFile "Clap/Compiler/Serialize/mul.r1cs"
  let mulW ← IO.FS.readBinFile "Clap/Compiler/Serialize/mul.wtns"
  return isZeroR1CS.toBytes == isZero && mulR1CS.toBytes == mul && mulWtns.toBytes == mulW &&
    (readR1CS isZero).toOption == some isZeroR1CS &&
    (readR1CS mul).toOption == some mulR1CS && (readWtns mulW).toOption == some mulWtns &&
    fileWitnessB bn254Prime mul mulW

/-- info: true -/
#guard_msgs in
#eval fixturesRead

/-! ### `validate` rejects each invalid input -/

/-- Whether `validate` rejects `r`. -/
def invalid (r : R1CSv1) : Bool := r.validate matches .error _

/-- `mulR1CS` with `c` as its only constraint. -/
def mulWithRow (c : Constraint) : R1CSv1 := { mulR1CS with constraints := #[c] }

/-- The constraint of `mulR1CS`. -/
def mulRow : Constraint := mulR1CS.constraints[0]!

#guard !invalid isZeroR1CS && !invalid mulR1CS
-- a count field disagreeing with its terms (the old writer wrote `take nA`)
#guard invalid (mulWithRow { mulRow with nA := 2 })
#guard invalid (mulWithRow { mulRow with nC := 0 })
-- header constraint count, wire map size, ONE's label, labels beyond nLabels
#guard invalid { isZeroR1CS with header.mConstraints := 1 }
#guard invalid { isZeroR1CS with header.mConstraints := 3 }
#guard invalid { isZeroR1CS with wireToLabelMap := #[0, 1, 2] }
#guard invalid { isZeroR1CS with header.nLabels := 3, wireToLabelMap := #[0, 1, 2, 3] }
#guard invalid { isZeroR1CS with wireToLabelMap := #[1, 0, 2, 3] }
-- coefficients: not below the prime (the old writer truncated them), zero
#guard invalid (mulWithRow { mulRow with termsB := #[(3, bn254Prime)] })
#guard invalid (mulWithRow { mulRow with termsB := #[(3, 2 ^ 256)] })
#guard invalid (mulWithRow { mulRow with termsB := #[(3, 0)] })
-- wire ids: unsorted, repeated, out of range
#guard invalid (mulWithRow { mulRow with nC := 2, termsC := #[(1, 1), (0, 1)] })
#guard invalid (mulWithRow { mulRow with nC := 2, termsC := #[(1, 1), (1, 1)] })
#guard invalid (mulWithRow { mulRow with termsA := #[(4, 1)] })
#guard !invalid (mulWithRow { mulRow with nC := 2, termsC := #[(0, 1), (1, 1)] })
-- field size: not the least multiple of 8 for the prime, or too small for it
#guard invalid { isZeroR1CS with header.fieldElemSize := 40 }
#guard invalid { isZeroR1CS with header.fieldElemSize := 24 }
#guard invalid { isZeroR1CS with header.prime := 1 }
-- input counts that do not fit after ONE
#guard invalid { isZeroR1CS with header.nPrvIn := 3 }
#guard !invalid { isZeroR1CS with header.nPrvIn := 2 }

#guard !(mulWtns.validate matches .error _)
-- fewer values than declared (the old writer wrote `take nVars`), a value not below the prime,
-- a field size that snarkjs would misread
#guard { mulWtns with nVars := 5 }.validate matches .error _
#guard { mulWtns with elements := #[1, 6, 2, bn254Prime] }.validate matches .error _
#guard { mulWtns with n8 := 40 }.validate matches .error _

/-! ### Round trips -/

local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- What `compileWithWitness` gives on the B1 programs at inputs they accept. -/
def compiledAll (passes : Opt.Passes) : List (R1CSv1 × Witness) :=
  [compiledOf sharedProgram #[2, 3, 4] #[] passes, compiledOf sharedProgram #[2] #[3, 4] passes,
    compiledOf dotSharedProgram #[1, 3, 2] #[] passes,
    compiledOf chainProgram #[2, 3, 2] #[] passes, compiledOf bitsProgram #[3, 0, 0] #[] passes,
    compiledOf isZeroProgram #[2, 2, 0] #[] passes,
    compiledOf isZeroSharedProgram #[0, 3, 0] #[] passes,
    compiledOf earlyOutputProgram #[3] #[] passes, compiledOf linearProgram #[1, 2, 3] #[] passes,
    compiledOf productProgram #[2, 3, 6] #[] passes,
    compiledOf (tiny productOne).toClapM #[3] #[5] passes,
    compiledOf (tiny shareCube).toClapM #[2] #[1] passes,
    compiledOf (tiny isZeroEq).toClapM #[0] #[1] passes,
    compiledOf (tiny bitEq).toClapM #[2] #[1] passes,
    compiledOf (tiny sharedNode).toClapM #[1] #[2] passes,
    compiledOf fpmulAp.toClapM #[1, 1, 1] #[] passes]

/-- Both values are well formed, `toBytes` gives the layout, the chunks make it up, and the reader
reads the value back. -/
def roundTrip (rw : R1CSv1 × Witness) : Bool :=
  let (r, wt) := rw
  wfB r && witnessWFB wt && r.toBytes == r.layout &&
    r.chunks.foldl (· ++ ·) .empty == r.layout && (readR1CS r.layout).toOption == some r &&
    wt.toBytes == wt.layout && wt.chunks.foldl (· ++ ·) .empty == wt.layout &&
    (readWtns wt.layout).toOption == some wt

example : passSets.all (fun passes ↦ (compiledAll passes).all roundTrip) = true := by
  native_decide

/-- `n` rows `w₁ · w₁ = c · w₁` over three wires at p = 7. -/
def bigR1CS (n : ℕ) : R1CSv1 :=
  ⟨⟨8, 7, 3, 0, 1, 1, 3, UInt32.ofNat n⟩,
    Serialize.arrayOfFn n fun i ↦
      (⟨1, 1, 1, #[(1, 1)], #[(1, 1)], #[(1, i % 6 + 1)]⟩ : Constraint),
    #[0, 1, 2], (), ()⟩

/-- `n` values below 7. -/
def bigWtns (n : ℕ) : Witness := ⟨8, 7, UInt32.ofNat n, Serialize.arrayOfFn n fun i ↦ i % 7⟩

/-- How many chunks of `chunkSize` or more bytes `encode` emits. -/
def fullChunks (chunks : List ByteArray) : ℕ := (chunks.filter (chunkSize ≤ ·.size)).length

-- Values that cross several chunk boundaries round trip too.
example : roundTrip (bigR1CS 5000, bigWtns 30000) = true ∧ fullChunks (bigR1CS 5000).chunks = 3 ∧
    fullChunks (bigWtns 30000).chunks = 3 := by
  native_decide

/-- The bytes that the file writers write, through temporary files. -/
def streamed (rw : R1CSv1 × Witness) : IO (ByteArray × ByteArray) := do
  let r1cs ← IO.FS.withTempFile fun _ path ↦ do
    serializeR1CS path rw.1
    IO.FS.readBinFile path
  let wtns ← IO.FS.withTempFile fun _ path ↦ do
    Witness.serializeWitness path rw.2
    IO.FS.readBinFile path
  return (r1cs, wtns)

/-- The writers write the layouts, on every program with both pass sets, on the fixtures and on
the large values. -/
def streamsLayouts : IO Bool := do
  let mut ok := true
  for rw in compiledAll {} ++ compiledAll Opt.all ++
      [(isZeroR1CS, mulWtns), (bigR1CS 5000, bigWtns 30000)] do
    let (a, b) ← streamed rw
    ok := ok && a == rw.1.layout && b == rw.2.layout
  return ok

/-- info: true -/
#guard_msgs in
#eval streamsLayouts

/-! ### One rejection for each check of the readers -/

/-- Two rows over four wires at p = 7. -/
def small : R1CSv1 :=
  ⟨⟨8, 7, 4, 0, 1, 1, 4, 2⟩,
    #[⟨1, 1, 2, #[(1, 1)], #[(2, 1)], #[(0, 3), (3, 6)]⟩,
      ⟨1, 1, 1, #[(3, 2)], #[(0, 1)], #[(1, 1)]⟩], #[0, 1, 2, 3], (), ()⟩

/-- A witness of `small`. -/
def smallWt : Witness := ⟨8, 7, 4, #[1, 4, 2, 2]⟩

/-- A file of the magic, the version, the section count and the sections. -/
def fileOf (magic : String) (version : UInt32) (sections : List (UInt32 × ByteArray))
    (count : ℕ := sections.length) : ByteArray :=
  sections.foldl (fun out s ↦ out ++ sectionHeader s.1 s.2.size ++ s.2)
    (prologue magic version (UInt32.ofNat count))

/-- The sections of `small` in the writer's order. -/
def smallSections : List (UInt32 × ByteArray) :=
  [(2, small.constraintsBytes), (1, small.header.bytes), (3, small.labelsBytes)]

/-- The sections of `smallWt`. -/
def wtSections : List (UInt32 × ByteArray) := [(1, smallWt.headerBytes), (2, smallWt.valuesBytes)]

/-- Whether the reader rejects `bytes`. -/
def rejects (bytes : ByteArray) : Bool := (readR1CS bytes).toOption.isNone

/-- Whether the witness reader rejects `bytes`. -/
def rejectsWtns (bytes : ByteArray) : Bool := (readWtns bytes).toOption.isNone

/-- Constraint 0 of `small`. -/
def row0 : Constraint := small.constraints[0]!

/-- `small` with `c` as constraint 0. -/
def withRow0 (c : Constraint) : R1CSv1 := { small with constraints := small.constraints.set! 0 c }

-- The helper writes the layout. The reader reads the value back whatever the order of the
-- sections, and the witness satisfies it.
#guard fileOf "r1cs" 1 smallSections == small.layout
#guard (readR1CS small.layout).toOption == some small
#guard (readR1CS (fileOf "r1cs" 1 [(1, small.header.bytes), (3, small.labelsBytes),
  (2, small.constraintsBytes)])).toOption == some small
#guard wfB small && witnessWFB smallWt && fileWitnessB 7 small.layout smallWt.layout
-- The magic, the version, and a section repeated, missing or of another type.
#guard rejects (fileOf "r1cx" 1 smallSections)
#guard rejects (fileOf "r1cs" 0 smallSections) && rejects (fileOf "r1cs" 2 smallSections)
#guard rejects (fileOf "r1cs" 1 (smallSections ++ [(3, small.labelsBytes)]))
#guard rejects (fileOf "r1cs" 1 (smallSections.take 2))
#guard rejects (fileOf "r1cs" 1 (smallSections ++ [(4, .empty)]))
-- A section count past the sections, and a byte after the last section.
#guard rejects (fileOf "r1cs" 1 smallSections 4) && rejects (small.layout.push 0)
-- Section 2 one row short or with a byte after its rows, and `mConstraints` off by one.
#guard rejects (fileOf "r1cs" 1 [(2, { small with constraints := #[row0] }.constraintsBytes),
  (1, small.header.bytes), (3, small.labelsBytes)])
#guard rejects (fileOf "r1cs" 1 [(2, small.constraintsBytes.push 0), (1, small.header.bytes),
  (3, small.labelsBytes)])
#guard rejects { small with header.mConstraints := 1 }.layout &&
  rejects { small with header.mConstraints := 3 }.layout
-- A wire id repeated, out of order or equal to `nWires`, a coefficient equal to the prime, and
-- a field size that is not the prime's.
#guard rejects (withRow0 { row0 with nC := 2, termsC := #[(3, 3), (3, 6)] }).layout
#guard rejects (withRow0 { row0 with nC := 2, termsC := #[(3, 6), (0, 3)] }).layout
#guard rejects (withRow0 { row0 with termsA := #[(4, 1)] }).layout
#guard rejects (withRow0 { row0 with termsB := #[(2, 7)] }).layout
#guard rejects { small with header.fieldElemSize := 16 }.layout
-- A prime below 2, and inputs that do not fit after ONE.
#guard rejects { small with header.prime := 1 }.layout
#guard rejects { small with header.nPrvIn := 3 }.layout
-- Accepted: a zero coefficient, inputs that just fit, and labels past `nLabels`.
#guard (readR1CS (withRow0 { row0 with termsC := #[(0, 0), (3, 6)] }).layout).isOk
#guard (readR1CS { small with header.nPrvIn := 2 }.layout).isOk
#guard (readR1CS { small with header.nLabels := 1 }.layout).isOk
-- The witness: the magic, the version, and a section repeated, missing or of another type.
#guard (readWtns smallWt.layout).toOption == some smallWt
#guard fileOf "wtns" 2 wtSections == smallWt.layout
#guard rejectsWtns (fileOf "wtnx" 2 wtSections) && rejectsWtns (fileOf "wtns" 1 wtSections)
#guard rejectsWtns (fileOf "wtns" 2 (wtSections ++ [(2, smallWt.valuesBytes)]))
#guard rejectsWtns (fileOf "wtns" 2 (wtSections.take 1))
#guard rejectsWtns (fileOf "wtns" 2 (wtSections ++ [(3, .empty)]))
-- A value count other than `nVars`, a value equal to the prime, and a wrong field size.
#guard rejectsWtns { smallWt with nVars := 5 }.layout &&
  rejectsWtns { smallWt with nVars := 3 }.layout
#guard rejectsWtns { smallWt with elements := #[1, 4, 2, 7] }.layout
#guard rejectsWtns { smallWt with n8 := 16 }.layout
-- Witnesses that read but fail `FileWitness`: three values for four wires, the prime 11, and a
-- value that fails a row.
#guard !rejectsWtns (⟨8, 7, 3, #[1, 4, 2]⟩ : Witness).layout &&
  !fileWitnessB 7 small.layout (⟨8, 7, 3, #[1, 4, 2]⟩ : Witness).layout
#guard !rejectsWtns (⟨8, 11, 4, #[1, 4, 2, 2]⟩ : Witness).layout &&
  !fileWitnessB 7 small.layout (⟨8, 11, 4, #[1, 4, 2, 2]⟩ : Witness).layout
#guard !rejectsWtns { smallWt with elements := #[1, 5, 2, 2] }.layout &&
  !fileWitnessB 7 small.layout { smallWt with elements := #[1, 5, 2, 2] }.layout

/-! ### Every new statement's hypotheses hold together on B1's example -/

theorem exR_wf : exR.WF := wfB_iff.mp (by native_decide)
theorem exWt_wf : exWt.WF := witnessWFB_iff.mp (by native_decide)

-- S8, `readR1CS_layout`, `readWtns_layout` and both `validate_eq_ok_iff`, which
-- also fail together on a value that is not well formed.
example : exR.WF ∧ exWt.WF ∧ exR.validate = .ok () ∧ exWt.validate = .ok () :=
  ⟨exR_wf, exWt_wf, eq_ok_getD (by native_decide), eq_ok_getD (by native_decide)⟩
example : ¬ { small with header.nPrvIn := 3 }.WF ∧
    ({ small with header.nPrvIn := 3 }.validate).isOk = false :=
  ⟨fun h ↦ absurd (wfB_iff.mpr h) (by native_decide), by native_decide⟩
-- S8, `rowsToR1CS_wf`.
example : rowsToR1CS exOut.1.rows 1 1 exOut.1.numWires exOut.2.wire (exNumVars + 1) = .ok exR ∧
    (∀ q ∈ exOut.1.rows, CanonicalOver exOut.1.numWires q.A ∧
      CanonicalOver exOut.1.numWires q.B ∧ CanonicalOver exOut.1.numWires q.C) ∧
    1 + 1 < exOut.1.numWires ∧ exOut.2.wire 0 = 0 ∧
    (∀ j < exOut.1.numWires, exOut.2.wire j < exNumVars + 1) ∧ exNumVars + 1 < UInt64.size ∧
    exOut.1.numWires < UInt32.size ∧ exOut.1.rows.size < UInt32.size ∧
    fieldSizeFor 7 < UInt32.size :=
  ⟨eq_ok_getD (by native_decide), (rowsWFB_iff.mp (by native_decide) : exOut.1.WF).2,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide⟩
-- S8, `toWtns_wf`.
example : exR.toWtns exT = exWt ∧ exR.WF ∧ exR.header.prime = 7 :=
  ⟨rfl, exR_wf, by native_decide⟩
-- `compile_wf`, `compile_validate`, `compile_sound_file`, `compile_accepts_file` and
-- `compile_complete_file`.
example : 1 + 1 = ex.numAlloc ∧ compile ex.toClapM 1 1 exPasses = .ok exCompiled ∧
    FileSat 7 exCompiled.layout (wireValue 7 exRun.2) ∧ ex.getConstraints exX := by
  refine ⟨rfl, eq_ok_getD (by native_decide), fileSatB_iff.mp (by native_decide), ?_⟩
  have h := (getConstraintsB_iff (ap := ex) (x := exX)).mp (by native_decide)
  with_reducible exact h
example : FileAccepts 7 exCompiled.layout fun i ↦ exX.toArray.getD i 0 :=
  ⟨_, eq_ok_getD (by native_decide), wireValue 7 exRun.2, satB_iff.mp (by native_decide),
    by native_decide⟩
-- `compileWithWitness_wf`, `compileWithWitness_checkOutput`, `compileWithWitness_validate`,
-- `writeR1CS_eq` and the `file*_layout` lemmas.
example : compileWithWitness ex.toClapM (exX.take 1).toArray (exX.drop 1).toArray exPasses =
    .ok exRun ∧ exRun.1.WF ∧ exRun.2.WF ∧ FileWitness 7 exRun.1.layout exRun.2.layout :=
  ⟨eq_ok_getD (by native_decide), wfB_iff.mp (by native_decide),
    witnessWFB_iff.mp (by native_decide), fileWitnessB_iff.mp (by native_decide)⟩

/-! ### B1's exhaustive tiny programs, through the bytes -/

/-- On every wire vector `FileSat` on the layout agrees with `Sat`, and on every input that the
model accepts the files of `compileWithWitness` satisfy `FileWitness`, with the inputs on wires 1
and 2 of the witness read back. -/
def throughBytes (prog : ClapM 7 Unit) (passes : Opt.Passes) : Bool :=
  let ap := tiny prog
  match compile ap.toClapM 1 1 passes with
  | .error _ => false
  | .ok r =>
    let read := readR1CS r.layout
    let m := r.header.nWires.toNat
    let sound := Opt.foldRange 0 (7 ^ (m - 1)) true fun ok k ↦
      ok && (satOf read (wiresAt m k) == satB r (wiresAt m k))
    let complete := Opt.foldRange 0 49 true fun ok k ↦
      let x := inputsOf (wiresAt 3 k)
      ok && match compileWithWitness ap.toClapM (x.take 1).toArray (x.drop 1).toArray passes with
        | .ok (r', wt) => getConstraintsB ap x && r' == r && fileWitnessB 7 r.layout wt.layout &&
            match readWtns wt.layout with
            | .ok wt' => wireValue 7 wt' 1 == x[0] && wireValue 7 wt' 2 == x[1]
            | .error _ => false
        | .error _ => !getConstraintsB ap x
    sound && complete

example : [productOne, shareCube, isZeroEq, bitEq, sharedNode].all (fun prog ↦
    passSets.all fun passes ↦ throughBytes prog passes) = true := by
  native_decide

end Clap.Test.SoundComplete.Files
