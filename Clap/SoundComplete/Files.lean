import Batteries.Lean.LawfulMonad
import Clap.SoundComplete.Stages.Files
import Clap.SoundComplete.Compile

/-! The file theorems, from the stage statements. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

variable {p : ℕ}

/-! ### A well formed value's file means what the value means -/

/-- On the layout of a well formed R1CS `FileSat` is `Sat`. -/
theorem fileSat_layout {r : R1CSv1} (hwf : r.WF) {w : ℕ → ZMod p} :
    FileSat p r.layout w ↔ r.Sat w := by
  refine ⟨fun ⟨r', h, hs⟩ ↦ ?_, fun hs ↦ ⟨r, readR1CS_layout hwf, hs⟩⟩
  rw [readR1CS_layout hwf, Except.ok.injEq] at h
  exact h ▸ hs

/-- On the layout of a well formed R1CS `FileAccepts` is `Accepts`. -/
theorem fileAccepts_layout {r : R1CSv1} (hwf : r.WF) {pub : ℕ → ZMod p} :
    FileAccepts p r.layout pub ↔ r.Accepts pub := by
  refine ⟨fun ⟨r', h, ha⟩ ↦ ?_, fun ha ↦ ⟨r, readR1CS_layout hwf, ha⟩⟩
  rw [readR1CS_layout hwf, Except.ok.injEq] at h
  exact h ▸ ha

/-- On the layouts of a well formed R1CS and witness `FileWitness` is the header agreement and
`Sat` on the witness's values. -/
theorem fileWitness_layout {r : R1CSv1} {wt : Witness} (hr : r.WF) (hw : wt.WF) :
    FileWitness p r.layout wt.layout ↔
      wt.prime = r.header.prime ∧ wt.nVars = r.header.nWires ∧ r.Sat (wireValue p wt) := by
  refine ⟨fun ⟨r', wt', h₁, h₂, h⟩ ↦ ?_,
    fun h ↦ ⟨r, wt, readR1CS_layout hr, readWtns_layout hw, h⟩⟩
  rw [readR1CS_layout hr, Except.ok.injEq] at h₁
  rw [readWtns_layout hw, Except.ok.injEq] at h₂
  subst h₁ h₂
  exact h

/-! ### What the compiler writes is well formed -/

/-- The R1CS that `compile` gives is well formed. -/
theorem compile_wf [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog] {nPub nPrv : ℕ}
    {passes : Opt.Passes} {r : R1CSv1} (hc : compile prog nPub nPrv passes = .ok r) : r.WF := by
  obtain ⟨hf, base, out, hlow, hpass, hr1cs⟩ := (compile_eq_ok_iff (runProgram_eq prog _)).mp hc
  have hr := firstUnallocatedRead_eq_none_iff.mp hf
  obtain ⟨hwf, h32⟩ := lowerRows_wf hlow
  have hreach := runRows_reached hr passes hwf rfl rfl
  rw [hpass] at hreach
  obtain ⟨hin, hrows⟩ := hreach.wf
  rw [hreach.numInputs] at hin
  exact rowsToR1CS_wf hr1cs hrows hin (hreach.wire_inputs 0 (Nat.zero_le _)) hreach.wire_lt
    (lt_trans h32 (by decide))

/-- What `compileWithWitness` gives is well formed, the witness has the R1CS's header, and it
starts with ONE. -/
theorem compileWithWitness_wf [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : compileWithWitness prog pub prv passes = .ok (r, wt)) :
    r.WF ∧ wt.WF ∧ wt.prime = r.header.prime ∧ wt.n8 = r.header.fieldElemSize ∧
      wt.nVars = r.header.nWires ∧ wt.elements[0]? = some 1 := by
  have hc := compileWithWitness_r1cs h
  have hwf := compile_wf hc
  obtain ⟨-, base, out, values, -, -, hwt, -⟩ :=
    (compileWithWitness_eq_ok_iff (pub := pub) (prv := prv)
      (runProgram_eq prog (pub ++ prv).size)).mp h
  exact ⟨hwf, toWtns_wf hwt hwf (compile_header hc).1⟩

/-! ### The self-checks never fire -/

/-- The guard that `writeR1CS` runs passes on everything `compileWithWitness` gives. -/
theorem compileWithWitness_checkOutput [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : compileWithWitness prog pub prv passes = .ok (r, wt)) : checkOutput r wt = .ok () := by
  obtain ⟨hr, hw, hp, hn8, hnv, h0⟩ := compileWithWitness_wf h
  have hrow := (firstFailingRow_eq_none_iff (compile_header (compileWithWitness_r1cs h)).1
    h0).mpr (compileWithWitness_sat h).1
  simp [checkOutput, R1CSv1.validate_eq_ok_iff.mpr hr, Witness.validate_eq_ok_iff.mpr hw, hp,
    hn8, hnv, h0, hrow, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The serializer's check passes on the R1CS that `compile` gives. -/
theorem compile_validate [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog] {nPub nPrv : ℕ}
    {passes : Opt.Passes} {r : R1CSv1} (hc : compile prog nPub nPrv passes = .ok r) :
    r.validate = .ok () :=
  R1CSv1.validate_eq_ok_iff.mpr (compile_wf hc)

/-- The serializers' checks pass on what `compileWithWitness` gives. -/
theorem compileWithWitness_validate [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : compileWithWitness prog pub prv passes = .ok (r, wt)) :
    r.validate = .ok () ∧ wt.validate = .ok () :=
  ⟨R1CSv1.validate_eq_ok_iff.mpr (compileWithWitness_wf h).1,
    Witness.validate_eq_ok_iff.mpr (compileWithWitness_wf h).2.1⟩

/-! ### Soundness and completeness on the files -/

/-- Soundness on the file: a witness of the R1CS that the bytes hold gives the model's constraints
at its input wires. -/
theorem compile_sound_file [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {w : ℕ → ZMod p}
    (hw : FileSat p r.layout w) : ap.getConstraints (Vector.ofFn fun i ↦ w (i + 1)) :=
  compile_sound hn hc ((fileSat_layout (compile_wf hc)).mp hw)

/-- The file accepts the public inputs exactly when some inputs that start with them satisfy the
model. -/
theorem compile_accepts_file [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {pub : ℕ → ZMod p} :
    FileAccepts p r.layout pub ↔
      ∃ x : Vector (ZMod p) ap.numAlloc,
        ap.getConstraints x ∧ ∀ i < nPub, x[i]? = some (pub i) := by
  rw [fileAccepts_layout (compile_wf hc)]
  exact compile_accepts hn hc

/-- Completeness on the files: on inputs that satisfy the model `compileWithWitness` gives files
that the prover accepts, with the inputs on wires `1 … n` of the witness read back. -/
theorem compile_complete_file [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {x : Vector (ZMod p) ap.numAlloc}
    (hx : ap.getConstraints x) :
    ∃ wt, compileWithWitness ap.toClapM (x.take nPub).toArray (x.drop nPub).toArray passes =
        .ok (r, wt) ∧
      FileWitness p r.layout wt.layout ∧ readWtns wt.layout = .ok wt ∧
      ∀ i : Fin ap.numAlloc, wireValue p wt (i + 1) = x[i] := by
  obtain ⟨wt, h, hsat, hin⟩ := compile_complete hn hc hx
  obtain ⟨hr, hw, hp, -, hnv, -⟩ := compileWithWitness_wf h
  exact ⟨wt, h, (fileWitness_layout hr hw).mpr ⟨hp, hnv, hsat⟩, readWtns_layout hw, hin⟩

/-! ### The bytes handed to the OS -/

/-- On a well formed R1CS the writer hands `Handle.write` its chunks, in order. -/
theorem serializeR1CS_bytes {r : R1CSv1} (hwf : r.WF) (path : System.FilePath) :
    serializeR1CS path r = writeAtomically path fun h ↦ r.chunks.forM h.write := by
  simp only [serializeR1CS, R1CSv1.validate_eq_ok_iff.mpr hwf, R1CSv1.encode_eq_forM]

/-- On a well formed witness the writer hands `Handle.write` its chunks, in order. -/
theorem serializeWitness_bytes {wt : Witness} (hwf : wt.WF) (path : System.FilePath) :
    Witness.serializeWitness path wt = writeAtomically path fun h ↦ wt.chunks.forM h.write := by
  simp only [Witness.serializeWitness, Witness.validate_eq_ok_iff.mpr hwf, Witness.encode_eq_forM]

/-- When `compileWithWitness` succeeds `writeR1CS` writes the chunks of the R1CS and of the
witness, then the symbol file, and returns 0. -/
theorem writeR1CS_eq [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (hcw : compileWithWitness prog pub prv passes = .ok (r, wt)) (base : System.FilePath) :
    writeR1CS prog pub prv base passes = (do
      writeAtomically (base.addExtension "r1cs") fun h ↦ r.chunks.forM h.write
      writeAtomically (base.addExtension "wtns") fun h ↦ wt.chunks.forM h.write
      serializeSym (base.addExtension "sym") r (s!"main.v{·}")
      return 0) := by
  obtain ⟨hr, hw, -⟩ := compileWithWitness_wf hcw
  rw [← serializeR1CS_bytes hr, ← serializeWitness_bytes hw]
  simp [writeR1CS, hcw, compileWithWitness_checkOutput hcw, bind, Except.bind, pure,
    Except.pure]

end Clap.SoundComplete
