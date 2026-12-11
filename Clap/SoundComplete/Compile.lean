import Clap.SoundComplete.Stages.ToWg
import Clap.SoundComplete.Stages.RowsPasses
import Clap.SoundComplete.Stages.RowsToR1CS

/-! The compiler theorems, from the stage statements. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

variable {p : ℕ}

/-! ### Helpers -/

/-- `getConstraints` is the model's constraints on the circuit of `getCircuit`. -/
theorem getConstraints_iff {ap : AllocatedProgram p} {x : Vector (ZMod p) ap.numAlloc} :
    ap.getConstraints x ↔
      [traceStore x.toArray, ap.getCircuit.2, ap.numAlloc|ap.getCircuit.1]ₑ.constraints :=
  Iff.rfl

/-- The public and the private part of an input vector make it up. -/
theorem take_append_drop {n : ℕ} (x : Vector (ZMod p) n) {k : ℕ} (hk : k ≤ n) :
    (x.take k).toArray ++ (x.drop k).toArray = x.toArray := by
  simp [Array.extract_append_extract, hk]

/-- A successful `compile` of an allocated program reads allocated refs and lowers the circuit of
`getCircuit`. -/
theorem compile_toClapM [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) :
    ap.getCircuit.1.ReadsAllocated ap.getCircuit.2 ap.numAlloc ∧
      ∃ base out, Lowers passes ap.getCircuit.1 (ap.getCircuit.1.toCs ap.getCircuit.2 ap.numAlloc)
        nPub nPrv (ap.getCircuit.1.numVars ap.numAlloc) base out r := by
  have hrun : runProgram ap.toClapM (nPub + nPrv) =
      (ap.getCircuit.1, ap.getCircuit.2, ap.getCircuit.1.toCs ap.getCircuit.2 ap.numAlloc) := by
    rw [hn]
    exact runProgram_toClapM ap
  obtain ⟨hf, hl⟩ := (compile_eq_ok_iff hrun).mp hc
  rw [hn] at hf hl
  exact ⟨firstUnallocatedRead_eq_none_iff.mp hf, hl⟩

/-- A witness of the R1CS gives the model's constraints at its input wires. -/
theorem sound_core [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n nPub nPrv : ℕ}
    (hn : nPub + nPrv = n) (hr : circuit.ReadsAllocated σ n) {passes : Opt.Passes}
    {base : Array (NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin} {r : R1CSv1}
    (hl : Lowers passes circuit (circuit.toCs σ n) nPub nPrv (circuit.numVars n) base out r)
    {w : ℕ → ZMod p} (hw : r.Sat w) :
    [traceStore (Vector.ofFn fun i : Fin n ↦ w (i + 1)).toArray, σ, n|circuit]ₑ.constraints := by
  obtain ⟨hlow, hpass, hr1cs⟩ := hl
  have hreach := runRows_sound (σ := σ) passes (lowerRows_wf hlow).1 hn rfl
  rw [hpass] at hreach
  obtain ⟨back, hback, hbi⟩ := hreach.sound
  have hW : out.1.numWires < UInt32.size := hreach.numWires_le.trans_lt (lowerRows_wf hlow).2
  have hbase := hback w ⟨hw.1, ((rowsToR1CS_sat hr1cs hreach.wf.2 hW w).mp hw).2⟩
  have hcs' := ((lowerRows_sat hlow (back w)).mp hbase).2
  have hvb : (circuit.toCs σ n).VarsBelow (traceOfWires (back w) (circuit.numVars n)).size := by
    rw [size_traceOfWires]
    exact toCs_varsBelow hr
  refine (toCs_sound hr (fun i hi ↦ ?_) ((runCs_sat passes hvb).mp hcs')).1
  have hiv : i < circuit.numVars n := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have hb := hbi w (i + 1) (show i + 1 ≤ nPub + nPrv by omega)
  simp [traceOfWires, hiv, hb]

/-- The model's constraints at `x` give the lowered rows on ONE and the honest trace. -/
theorem base_of_model [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {passes : Opt.Passes} {nPub nPrv : ℕ}
    {base : Array (NormalQuadratic p)}
    (hlow : lowerRows (Opt.runCs passes (circuit.toCs σ n)).1 nPub nPrv (circuit.numVars n) =
      .ok base)
    {x : Vector (ZMod p) n} (hx : [traceStore x.toArray, σ, n|circuit]ₑ.constraints) :
    Opt.Rows.Sat ⟨circuit.numVars n + 1, nPub + nPrv, base⟩
      (fullWires (honestTrace circuit σ x.toArray)) := by
  have hT : (honestTrace circuit σ x.toArray).size = circuit.numVars n := by
    rw [size_honestTrace, Vector.size_toArray]
  have hvb : (circuit.toCs σ n).VarsBelow (honestTrace circuit σ x.toArray).size := by
    rw [hT]
    exact toCs_varsBelow hr
  have hcs := (runCs_sat passes hvb).mpr (toCs_complete hr hx)
  refine (lowerRows_sat hlow _).mpr ⟨by simp [fullWires], ?_⟩
  rw [← hT, traceOfWires_fullWires]
  exact hcs

/-- The honest trace through the wire map of the passes satisfies the R1CS and carries the
inputs. -/
theorem complete_core [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n nPub nPrv : ℕ}
    (hn : nPub + nPrv = n) (hr : circuit.ReadsAllocated σ n) {passes : Opt.Passes}
    {base : Array (NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin} {r : R1CSv1}
    (hl : Lowers passes circuit (circuit.toCs σ n) nPub nPrv (circuit.numVars n) base out r)
    {x : Vector (ZMod p) n} (hx : [traceStore x.toArray, σ, n|circuit]ₑ.constraints) :
    r.Sat (fullWires (honestTrace circuit σ x.toArray) ∘ out.2.wire) ∧
      ∀ i : Fin n, (fullWires (honestTrace circuit σ x.toArray) ∘ out.2.wire) (i + 1) = x[i] := by
  obtain ⟨hlow, hpass, hr1cs⟩ := hl
  have hreach := runRows_reached hr passes (lowerRows_wf hlow).1 hn rfl
  rw [hpass] at hreach
  have hout := hreach.complete _ ⟨x, hx, rfl⟩ (base_of_model hr hlow hx)
  have hW : out.1.numWires < UInt32.size := hreach.numWires_le.trans_lt (lowerRows_wf hlow).2
  refine ⟨(rowsToR1CS_sat hr1cs hreach.wf.2 hW _).mpr ⟨?_, hout.2⟩, fun i ↦ ?_⟩
  · show fullWires _ (out.2.wire 0) = 1
    rw [hreach.wire_inputs 0 (Nat.zero_le _)]
    simp [fullWires]
  · show fullWires _ (out.2.wire (i + 1)) = x[i]
    rw [hreach.wire_inputs (i + 1) (show (i : ℕ) + 1 ≤ nPub + nPrv by omega)]
    simp [fullWires, honestTrace_inputs _ _ _ (show (i : ℕ) < x.toArray.size by simp)]

/-- The witness of `toWtns` on a trace whose wires satisfy the lowered rows satisfies the R1CS
and carries the trace's inputs. -/
theorem witness_core [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n nPub nPrv : ℕ}
    (hn : nPub + nPrv = n) (hr : circuit.ReadsAllocated σ n) {passes : Opt.Passes}
    {base : Array (NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin} {r : R1CSv1}
    (hl : Lowers passes circuit (circuit.toCs σ n) nPub nPrv (circuit.numVars n) base out r)
    {T : Array (ZMod p)} (hhon : Honest circuit σ n (fullWires T))
    (hbase : Opt.Rows.Sat ⟨circuit.numVars n + 1, nPub + nPrv, base⟩ (fullWires T))
    {wt : Witness} (hwt : Compilation.toWtns ⟨r, circuit.numVars n⟩ T = wt) :
    r.Sat (wireValue p wt) ∧ ∀ i < n, wireValue p wt (i + 1) = T[i]?.getD 0 := by
  obtain ⟨hlow, hpass, hr1cs⟩ := hl
  obtain ⟨hwf, h32⟩ := lowerRows_wf hlow
  have hreach := runRows_reached hr passes hwf hn rfl
  rw [hpass] at hreach
  have hout := hreach.complete _ hhon hbase
  obtain ⟨-, -, -, -, -, -, hmap⟩ := rowsToR1CS_ok hr1cs
  have hlabel : ∀ j < out.1.numWires, out.2.wire j < UInt64.size := fun j hj ↦
    lt_trans (hreach.wire_lt j hj) (lt_trans h32 (by decide))
  have hval := (toWtns_ok hmap hlabel hwt).2.2.2
  have hins : out.1.numInputs = nPub + nPrv := hreach.numInputs
  have hlt : nPub + nPrv < out.1.numWires := hins ▸ hreach.wf.1
  have hW : out.1.numWires < UInt32.size := hreach.numWires_le.trans_lt h32
  refine ⟨(rowsToR1CS_sat hr1cs hreach.wf.2 hW _).mpr ⟨?_, fun q hq ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [hval 0 (by omega), hreach.wire_inputs 0 (Nat.zero_le _)]
    simp [fullWires]
  · refine (holds_congr fun t ht ↦ hval t.1 ?_).mpr (hout.2 q hq)
    obtain ⟨hA, hB, hC⟩ := hreach.wf.2 q hq
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact (hA.2 t ht).1
    · exact (hB.2 t ht).1
    · exact (hC.2 t ht).1
  · rw [hval (i + 1) (by omega), hreach.wire_inputs (i + 1) (show i + 1 ≤ nPub + nPrv by omega)]
    simp [fullWires]

/-- On inputs whose honest trace satisfies the lowered rows, `compileWithWitness` gives the R1CS
and the witness of that trace. -/
theorem compileWithWitness_of [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hrun : runProgram prog n = (circuit, σ, circuit.toCs σ n))
    (hr : circuit.ReadsAllocated σ n) {pub prv : Array (ZMod p)} (hsize : (pub ++ prv).size = n)
    {passes : Opt.Passes} {base : Array (NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin}
    {r : R1CSv1}
    (hl : Lowers passes circuit (circuit.toCs σ n) pub.size prv.size (circuit.numVars n) base out r)
    (hbase : ∀ q ∈ base, q.Holds (fullWires (honestTrace circuit σ (pub ++ prv))))
    {wt : Witness}
    (hwt : Compilation.toWtns ⟨r, circuit.numVars n⟩ (honestTrace circuit σ (pub ++ prv)) = wt) :
    compileWithWitness prog pub prv passes = .ok (r, wt) := by
  subst hsize
  exact (compileWithWitness_eq_ok_iff hrun).mpr ⟨firstUnallocatedRead_eq_none_iff.mpr hr, base,
    out, _, hl, toWg_run? hr _, hwt, firstFailingQuadratic_eq_none_iff.mpr hbase⟩

/-- A successful `compileWithWitness` gives the model's constraints at its inputs. -/
theorem model_of_compileWithWitness [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : compileWithWitness prog pub prv passes = .ok (r, wt)) :
    [traceStore (pub ++ prv), prog.getHashConsState (pub ++ prv).size {}, (pub ++ prv).size|
      prog.getCircuit (pub ++ prv).size {}]ₑ.constraints := by
  obtain ⟨hf, base, out, values, ⟨hlow, -, -⟩, hwg, -, hffq⟩ :=
    (compileWithWitness_eq_ok_iff (pub := pub) (prv := prv)
      (runProgram_eq prog (pub ++ prv).size)).mp h
  have hr := firstUnallocatedRead_eq_none_iff.mp hf
  rw [toWg_run? hr] at hwg
  obtain rfl := (Except.ok.inj hwg).symm
  have hT := size_honestTrace (prog.getCircuit (pub ++ prv).size {})
    (prog.getHashConsState (pub ++ prv).size {}) (pub ++ prv)
  have hcs' := ((lowerRows_sat hlow _).mp
    ⟨by simp [fullWires], firstFailingQuadratic_eq_none_iff.mp hffq⟩).2
  rw [← hT] at hcs'
  erw [traceOfWires_fullWires] at hcs'
  have hvb : ((prog.getCircuit (pub ++ prv).size {}).toCs
      (prog.getHashConsState (pub ++ prv).size {}) (pub ++ prv).size).VarsBelow
        (honestTrace (prog.getCircuit (pub ++ prv).size {})
          (prog.getHashConsState (pub ++ prv).size {}) (pub ++ prv)).size := by
    rw [hT]
    exact toCs_varsBelow hr
  exact (toCs_sound hr (x := (pub ++ prv).toVector) (fun i hi ↦ by
    rw [honestTrace_inputs _ _ _ hi]
    simp) ((runCs_sat passes hvb).mp hcs')).1

/-! ### The compiler theorems -/

/-- Soundness: a witness of the R1CS gives the model's constraints at its input wires. -/
theorem compile_sound [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {w : ℕ → ZMod p} (hw : r.Sat w) :
    ap.getConstraints (Vector.ofFn fun i ↦ w (i + 1)) := by
  obtain ⟨hr, base, out, hl⟩ := compile_toClapM hn hc
  exact getConstraints_iff.mpr (sound_core hn hr hl hw)

/-- The header names the prime, no outputs, and the public and private inputs. -/
theorem compile_header [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog] {nPub nPrv : ℕ}
    {passes : Opt.Passes} {r : R1CSv1} (hc : compile prog nPub nPrv passes = .ok r) :
    r.header.prime = p ∧ r.header.nPubOut = 0 ∧ r.header.nPubIn.toNat = nPub ∧
      r.header.nPrvIn.toNat = nPrv := by
  obtain ⟨-, base, out, hlow, hpass, hr1cs⟩ := (compile_eq_ok_iff (runProgram_eq prog _)).mp hc
  obtain ⟨hwf, h32⟩ := lowerRows_wf hlow
  have hreach := runRows_sound (σ := prog.getHashConsState (nPub + nPrv) {}) passes hwf rfl rfl
  rw [hpass] at hreach
  obtain ⟨hin, -⟩ := hreach.wf
  rw [hreach.numInputs] at hin
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := rowsToR1CS_header hr1cs hin (hreach.numWires_le.trans_lt h32)
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Completeness, C1: inputs that satisfy the model have a witness of the R1CS that carries
them. -/
theorem compile_complete_exists [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {x : Vector (ZMod p) ap.numAlloc}
    (hx : ap.getConstraints x) :
    ∃ w : ℕ → ZMod p, r.Sat w ∧ ∀ i : Fin ap.numAlloc, w (i + 1) = x[i] := by
  obtain ⟨hr, base, out, hl⟩ := compile_toClapM hn hc
  exact ⟨_, complete_core hn hr hl (getConstraints_iff.mp hx)⟩

/-- Completeness, C3: on inputs that satisfy the model `compileWithWitness` gives the R1CS of
`compile` and a witness of it that carries the inputs. -/
theorem compile_complete [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {x : Vector (ZMod p) ap.numAlloc}
    (hx : ap.getConstraints x) :
    ∃ wt, compileWithWitness ap.toClapM (x.take nPub).toArray (x.drop nPub).toArray passes =
        .ok (r, wt) ∧
      r.Sat (wireValue p wt) ∧ ∀ i : Fin ap.numAlloc, wireValue p wt (i + 1) = x[i] := by
  obtain ⟨hr, base, out, hl⟩ := compile_toClapM hn hc
  have hle : nPub ≤ ap.numAlloc := hn ▸ Nat.le_add_right nPub nPrv
  have happ := take_append_drop x hle
  have hpub : (x.take nPub).toArray.size = nPub := by simp [hle]
  have hprv : (x.drop nPub).toArray.size = nPrv := by simp; omega
  have hbase := base_of_model hr hl.1 (getConstraints_iff.mp hx)
  refine ⟨Compilation.toWtns ⟨r, ap.getCircuit.1.numVars ap.numAlloc⟩
      (honestTrace ap.getCircuit.1 ap.getCircuit.2 x.toArray),
    compileWithWitness_of (runProgram_toClapM ap) hr (by rw [happ, Vector.size_toArray])
      (by rw [hpub, hprv]; exact hl) ?_ ?_, ?_⟩
  · rw [happ]
    exact hbase.2
  · rw [happ]
  · obtain ⟨hsat, hin⟩ := witness_core hn hr hl ⟨x, getConstraints_iff.mp hx, rfl⟩ hbase rfl
    refine ⟨hsat, fun i ↦ ?_⟩
    rw [hin i i.2, honestTrace_inputs _ _ _ (show (i : ℕ) < x.toArray.size by simp)]
    simp

/-- Completeness, C2: every witness `compileWithWitness` gives satisfies its R1CS and carries its
inputs. -/
theorem compileWithWitness_sat [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : compileWithWitness prog pub prv passes = .ok (r, wt)) :
    r.Sat (wireValue p wt) ∧
      ∀ i (hi : i < (pub ++ prv).size), wireValue p wt (i + 1) = (pub ++ prv)[i] := by
  obtain ⟨hf, base, out, values, hl, hwg, hwt, hffq⟩ :=
    (compileWithWitness_eq_ok_iff (pub := pub) (prv := prv)
      (runProgram_eq prog (pub ++ prv).size)).mp h
  have hr := firstUnallocatedRead_eq_none_iff.mp hf
  rw [toWg_run? hr] at hwg
  obtain rfl := (Except.ok.inj hwg).symm
  obtain ⟨hsat, hin⟩ := witness_core Array.size_append.symm hr hl
    ⟨(pub ++ prv).toVector, model_of_compileWithWitness h, rfl⟩
    ⟨by simp [fullWires], firstFailingQuadratic_eq_none_iff.mp hffq⟩ hwt
  refine ⟨hsat, fun i hi ↦ ?_⟩
  rw [hin i hi]
  erw [honestTrace_inputs _ _ _ hi]
  show (pub ++ prv)[i]?.getD 0 = (pub ++ prv)[i]
  rw [Array.getElem?_eq_getElem hi, Option.getD_some]

/-- With the R1CS of `compile`, `compileWithWitness` succeeds exactly on the inputs that satisfy
the model. -/
theorem compileWithWitness_ok_iff [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {x : Vector (ZMod p) ap.numAlloc} :
    (∃ wt, compileWithWitness ap.toClapM (x.take nPub).toArray (x.drop nPub).toArray passes =
      .ok (r, wt)) ↔ ap.getConstraints x := by
  refine ⟨fun ⟨wt, h⟩ ↦ ?_, fun hx ↦ (compile_complete hn hc hx).imp fun _ h ↦ h.1⟩
  have hm := model_of_compileWithWitness h
  rw [take_append_drop x (hn ▸ Nat.le_add_right nPub nPrv), Vector.size_toArray] at hm
  have hpair := (runProgram_eq ap.toClapM ap.numAlloc).symm.trans (runProgram_toClapM ap)
  simp only [Prod.mk.injEq] at hpair
  rw [hpair.1, hpair.2.1] at hm
  exact getConstraints_iff.mpr hm

/-- The R1CS that `writeR1CS` writes is the R1CS of `compile`. -/
theorem compileWithWitness_r1cs [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : compileWithWitness prog pub prv passes = .ok (r, wt)) :
    compile prog pub.size prv.size passes = .ok r := by
  obtain ⟨hf, base, out, values, hl, -⟩ :=
    (compileWithWitness_eq_ok_iff (pub := pub) (prv := prv)
      (runProgram_eq prog (pub ++ prv).size)).mp h
  rw [Array.size_append] at hf hl
  exact (compile_eq_ok_iff (runProgram_eq prog (pub.size + prv.size))).mpr ⟨hf, base, out, hl⟩

/-- The R1CS accepts the public inputs exactly when some inputs that start with them satisfy the
model. -/
theorem compile_accepts [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
    {nPub nPrv : ℕ} (hn : nPub + nPrv = ap.numAlloc) {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) {pub : ℕ → ZMod p} :
    r.Accepts pub ↔
      ∃ x : Vector (ZMod p) ap.numAlloc,
        ap.getConstraints x ∧ ∀ i < nPub, x[i]? = some (pub i) := by
  obtain ⟨-, hout, hin, -⟩ := compile_header hc
  have hpubs : r.header.nPubOut.toNat + r.header.nPubIn.toNat = nPub := by
    rw [hout, hin]
    simp
  constructor
  · rintro ⟨w, hw, hwp⟩
    refine ⟨Vector.ofFn fun i ↦ w (i + 1), compile_sound hn hc hw, fun i hi ↦ ?_⟩
    have hi' : i < ap.numAlloc := by omega
    simp [hi', hwp i (by omega)]
  · rintro ⟨x, hx, hxp⟩
    obtain ⟨w, hw, hwx⟩ := compile_complete_exists hn hc hx
    refine ⟨w, hw, fun i hi ↦ ?_⟩
    have hi' : i < ap.numAlloc := by omega
    have hx' := hxp i (by omega)
    rw [Vector.getElem?_eq_getElem hi', Option.some_inj] at hx'
    rw [← hx']
    exact hwx ⟨i, hi'⟩

/-- `checkOutput` passes only on a witness that satisfies an R1CS over `p`. -/
theorem checkOutput_sat [Fact p.Prime] {r : R1CSv1} {wt : Witness} (hp : r.header.prime = p)
    (h : checkOutput r wt = .ok ()) : r.Sat (wireValue p wt) := by
  obtain ⟨h0, hrow⟩ := checkOutput_ok h
  exact (firstFailingRow_eq_none_iff hp h0).mp hrow

end Clap.SoundComplete
