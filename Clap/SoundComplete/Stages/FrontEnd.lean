import Clap.SoundComplete.R1CS
import Clap.SoundComplete.MonotonicSpec
import Clap.Compiler.Compile

/-! S0, the front end. `compile` and `compileWithWitness` as the pipeline they run, and the
allocation check as the model's well-formedness. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

universe u v

variable {p : ℕ}

/-- The store that holds `T[i]` at slot `i`, as `runSpec` and `getConstraints` build it. -/
def traceStore (T : Array (ZMod p)) : VarStore p := .ofArray (T.zipIdx.map Prod.swap)

/-- Slot `i` of the store of `T` holds `T[i]`. -/
theorem getElem?_traceStore (T : Array (ZMod p)) (i : ℕ) : (traceStore T)[i]? = T[i]? := by
  rcases T with ⟨l⟩
  simp [traceStore, Std.ExtTreeMap.toArray_eq_toArray, Std.ExtTreeMap.ofList_eq_insertMany_empty,
    Std.ExtTreeMap.getElem?_insertMany_eq_getElem?]

/-- Every operand of each gate is a ref of `σ` over inputs and outputs of earlier gates. -/
def _root_.Clap.Circuit.ReadsAllocated (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) : Prop :=
  ∀ i (hi : i < circuit.size), ∀ e ∈ Gate.args circuit[i],
    VarsIn σ e (Set.Iio (n + Circuit.numAllocStep (circuit.take i)))

/-- ONE then the trace, the wires `compileWithWitness` checks the rows on. -/
def fullWires (T : Array (ZMod p)) (i : ℕ) : ZMod p := if i = 0 then 1 else T[i - 1]?.getD 0

/-- The lowering, the rows passes and the R1CS of `compile` succeed with these results. -/
def Lowers [Fact p.Prime] (passes : Opt.Passes) (circuit : Circuit) (cs : ConstraintSystem p)
    (nPub nPrv numVars : ℕ) (base : Array (NormalQuadratic p)) (out : Opt.Rows p × Opt.RowsOrigin)
    (r : R1CSv1) : Prop :=
  lowerRows (Opt.runCs passes cs).1 nPub nPrv numVars = .ok base ∧
    Opt.runRows passes circuit cs.σ ⟨numVars + 1, nPub + nPrv, base⟩ = out ∧
    rowsToR1CS out.1.rows nPub nPrv out.1.numWires out.2.wire (numVars + 1) = .ok r

/-- One run of a program is its circuit, its heap and their constraint system. -/
theorem runProgram_eq [Fact p.Prime] (prog : ClapM p Unit) (n : ℕ) :
    runProgram prog n = (prog.getCircuit n {}, prog.getHashConsState n {},
      (prog.getCircuit n {}).toCs (prog.getHashConsState n {}) n) :=
  rfl

/-- Run at `ap.numAlloc`, the program of `ap` gives the circuit and heap of `getCircuit`. -/
theorem runProgram_toClapM [Fact p.Prime] (ap : AllocatedProgram p) :
    runProgram ap.toClapM ap.numAlloc =
      (ap.getCircuit.1, ap.getCircuit.2, ap.getCircuit.1.toCs ap.getCircuit.2 ap.numAlloc) := by
  have hc : ap.toClapM.getCircuit ap.numAlloc {} = ap.getCircuit.1 := by
    simp only [AllocatedProgram.toClapM, ClapM.getCircuit_bind, ClapM.getCircuit_liftM,
      ClapM.getResult_liftM, ClapM.getNumAlloc_liftM, ClapM.getHashConsState_liftM,
      Array.empty_append]
    rfl
  rw [runProgram_eq, hc]
  rfl

/-- A bind of `Except` succeeds exactly when both of its steps do. -/
theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- Renaming the error of `Except` keeps its success. -/
theorem except_mapError_eq_ok {ε ε' α : Type} {x : Except ε α} {g : ε → ε'} {a : α} :
    x.mapError g = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-- A map of `Except` succeeds exactly when its argument does. -/
theorem except_map_eq_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp

/-- `lowerWithPasses` succeeds with these results exactly when `Lowers` holds. -/
theorem lowerWithPasses_eq_ok_iff [Fact p.Prime] {passes : Opt.Passes} {trace : Unit → Trace}
    {circuit : Circuit} {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {base : Array (NormalQuadratic p)} {r : R1CSv1} {origin : Opt.RowsOrigin} :
    lowerWithPasses passes trace circuit cs nPub nPrv numVars = .ok (base, r, origin) ↔
      ∃ out, Lowers passes circuit cs nPub nPrv numVars base out r ∧ out.2 = origin := by
  unfold lowerWithPasses Lowers
  rcases hcs : Opt.runCs passes cs with ⟨opt, node⟩
  dsimp only
  rw [except_mapError_eq_ok, except_bind_eq_ok]
  constructor
  · rintro ⟨base', hl, h⟩
    rcases hrr : Opt.runRows passes circuit cs.σ ⟨numVars + 1, nPub + nPrv, base'⟩ with ⟨out, o⟩
    rw [hrr] at h
    dsimp only at h
    obtain ⟨r', hr, h⟩ := except_bind_eq_ok.mp h
    cases h
    exact ⟨_, ⟨hl, hrr, hr⟩, rfl⟩
  · rintro ⟨⟨out, o⟩, ⟨hl, hrr, hr⟩, rfl⟩
    refine ⟨base, hl, ?_⟩
    rw [hrr]
    exact except_bind_eq_ok.mpr ⟨r, hr, rfl⟩

/-- `compile` succeeds exactly when the allocation check passes and the lowering, the passes and
the R1CS succeed. -/
theorem compile_eq_ok_iff [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog] {nPub nPrv : ℕ}
    {passes : Opt.Passes} {circuit : Circuit} {σ : HashConsSt p} {cs : ConstraintSystem p}
    (hrun : runProgram prog (nPub + nPrv) = (circuit, σ, cs)) {r : R1CSv1} :
    compile prog nPub nPrv passes = .ok r ↔
      firstUnallocatedRead circuit σ (nPub + nPrv) = none ∧
        ∃ base out,
          Lowers passes circuit cs nPub nPrv (circuit.numVars (nPub + nPrv)) base out r := by
  unfold compile
  dsimp only
  rw [hrun]
  dsimp only
  cases hf : firstUnallocatedRead circuit σ (nPub + nPrv) with
  | some ge =>
    obtain ⟨g, e⟩ := ge
    simp only [reduceCtorEq, false_and, iff_false]
    exact fun h ↦ nomatch h
  | none =>
    simp only [true_and]
    rw [except_map_eq_ok]
    constructor
    · rintro ⟨⟨base, r', origin⟩, hlw, rfl⟩
      obtain ⟨out, hl, -⟩ := lowerWithPasses_eq_ok_iff.mp hlw
      exact ⟨base, out, hl⟩
    · rintro ⟨base, out, hl⟩
      exact ⟨(base, r, out.2), lowerWithPasses_eq_ok_iff.mpr ⟨out, hl, rfl⟩, rfl⟩

/-- `compileWithWitness` succeeds exactly when `compile` would, the witness generator and `toWtns`
succeed, and the lowered rows hold on ONE and the trace. -/
theorem compileWithWitness_eq_ok_iff [Fact p.Prime] {prog : ClapM p Unit} [HasTrace prog]
    {pub prv : Array (ZMod p)} {passes : Opt.Passes} {circuit : Circuit} {σ : HashConsSt p}
    {cs : ConstraintSystem p} (hrun : runProgram prog (pub ++ prv).size = (circuit, σ, cs))
    {r : R1CSv1} {wt : Witness} :
    compileWithWitness prog pub prv passes = .ok (r, wt) ↔
      firstUnallocatedRead circuit σ (pub ++ prv).size = none ∧
        ∃ base out values,
          Lowers passes circuit cs pub.size prv.size (circuit.numVars (pub ++ prv).size) base
            out r ∧
          (circuit.toWg σ (pub ++ prv).size).run? (pub ++ prv).toVector = .ok values ∧
          Compilation.toWtns ⟨r, circuit.numVars (pub ++ prv).size⟩ values = .ok wt ∧
          firstFailingQuadratic base (fullWires values) = none := by
  unfold compileWithWitness
  dsimp only
  rw [hrun]
  dsimp only
  cases hf : firstUnallocatedRead circuit σ (pub ++ prv).size with
  | some ge =>
    obtain ⟨g, e⟩ := ge
    simp only [reduceCtorEq, false_and, iff_false]
    exact fun h ↦ nomatch h
  | none =>
    simp only [true_and]
    constructor
    · intro h
      obtain ⟨⟨base, r1, o⟩, hlw, h⟩ := except_bind_eq_ok.mp h
      obtain ⟨out, hl, rfl⟩ := lowerWithPasses_eq_ok_iff.mp hlw
      obtain ⟨values, hv, h⟩ := except_bind_eq_ok.mp h
      obtain ⟨w, hw, h⟩ := except_bind_eq_ok.mp h
      rw [except_mapError_eq_ok] at hw
      split at h
      · exact nomatch h
      · rename_i hq
        cases h
        refine ⟨base, out, values, hl, hv, hw, ?_⟩
        cases hq' : firstFailingQuadratic base (fullWires values) with
        | none => rfl
        | some v =>
          obtain ⟨i, a, b, c⟩ := v
          exact (hq i a b c hq').elim
    · rintro ⟨base, out, values, hl, hv, hw, hq⟩
      refine except_bind_eq_ok.mpr
        ⟨(base, r, out.2), lowerWithPasses_eq_ok_iff.mpr ⟨out, hl, rfl⟩, ?_⟩
      refine except_bind_eq_ok.mpr ⟨values, hv, ?_⟩
      refine except_bind_eq_ok.mpr ⟨wt, except_mapError_eq_ok.mpr hw, ?_⟩
      split
      · rename_i heq
        exact nomatch hq.symm.trans heq
      · rfl

/-- `checkOutput` passes only on a witness that starts with ONE and satisfies every row. -/
theorem checkOutput_ok {r : R1CSv1} {wt : Witness} (h : checkOutput r wt = .ok ()) :
    wt.elements[0]? = some 1 ∧ firstFailingRow r wt.elements = none := by
  unfold checkOutput at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := except_bind_eq_ok.mp h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨hc.2, ?_⟩
    split at h
    · exact nomatch h
    · rename_i hq
      cases hq' : firstFailingRow r wt.elements with
      | none => rfl
      | some v =>
        obtain ⟨row, rest⟩ := v
        exact (hq row rest hq').elim
  · obtain ⟨_, h1, -⟩ := except_bind_eq_ok.mp h
    exact nomatch h1

/-- A property that every step of `foldIdx` keeps holds at its end. -/
theorem _root_.Clap.Opt.foldIdx_induction {α : Type u} {β : Type v} {as : Array α} {init : β}
    {f : β → α → ℕ → β} (P : ℕ → β → Prop) (h0 : P 0 init)
    (hs : ∀ i (hi : i < as.size) acc, P i acc → P (i + 1) (f acc as[i] i)) :
    P as.size (Opt.foldIdx as init f) := by
  have key : ∀ n i acc, as.size - i = n → i ≤ as.size → P i acc →
      P as.size (Opt.foldIdx.go as f i acc) := by
    intro n
    induction n with
    | zero =>
      intro i acc hn hi hp
      rw [Opt.foldIdx.go, dif_neg (by omega)]
      rwa [show as.size = i by omega]
    | succ n ih =>
      intro i acc hn hi hp
      rw [Opt.foldIdx.go, dif_pos (by omega)]
      exact ih (i + 1) _ (by omega) (by omega) (hs i (by omega) acc hp)
  exact key _ 0 init rfl (Nat.zero_le _) h0

/-- The children of a heap node come before it. -/
theorem lt_of_deref_eq_binOp {σ : HashConsSt p} {e l r : ExprRef} {op : BinaryOp}
    (h : *ₑ⦃e, σ⦄ = some (.binary_op l r op)) : l < e ∧ r < e := by
  have he : e < σ.exprs.size := (Array.getElem?_eq_some_iff.mp h).1
  have hw := σ.wellFormed e he
  rw [show σ.exprs[e]? = some (.binary_op l r op) from h] at hw
  simpa [CacheExpr.wellFormed] using hw

/-- A constant node has no variables. -/
theorem varSet_eq_empty_of_deref_eq_c {e : Expr p} {k : ZMod p} (h : *ₑe = some (.c k)) :
    e.varSet = ∅ := by
  unfold Expr.varSet
  split <;> simp_all

/-- The entry of `maxVariables` bounds the variables of each ref exactly. -/
theorem maxVariables_spec (σ : HashConsSt p) :
    (maxVariables σ).size = σ.size ∧ ∀ e (he : e < (maxVariables σ).size) a,
      (∀ m ∈ (maxVariables σ)[e], m < a) ↔ ⦃e, σ⦄.varSet ⊆ Set.Iio a := by
  unfold maxVariables
  refine Opt.foldIdx_induction (P := fun k (out : Array (Option ℕ)) ↦ out.size = k ∧
    ∀ e (he : e < out.size) a, (∀ m ∈ out[e], m < a) ↔ ⦃e, σ⦄.varSet ⊆ Set.Iio a)
    ⟨by simp, by simp⟩ ?_
  rintro k hk out ⟨hs, hout⟩
  have hd : *ₑ⦃k, σ⦄ = some σ.exprs[k] := Array.getElem?_eq_getElem hk
  refine ⟨by simp [hs], fun e he a ↦ ?_⟩
  rw [Array.size_push] at he
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
  · rw [Array.getElem_push_lt he]
    exact hout e he a
  · rw [Array.getElem_push_eq]
    subst hs
    generalize hn : σ.exprs[out.size] = node at hd
    cases node with
    | c k => simp [varSet_eq_empty_of_deref_eq_c hd]
    | v i =>
      have hv : ⦃out.size, σ⦄.varSet = {i} := Set.ext fun _ ↦ varSet.mem_varSet_of_deref_v hd
      simp [hv]
    | binary_op l r op =>
      obtain ⟨hl, hr⟩ := lt_of_deref_eq_binOp hd
      have hu : ⦃out.size, σ⦄.varSet = ⦃l, σ⦄.varSet ∪ ⦃r, σ⦄.varSet :=
        Set.ext fun _ ↦ varSet.mem_varSet_of_deref_binOp hd
      rw [hu, Set.union_subset_iff, ← hout l hl a, ← hout r hr a]
      dsimp only
      rw [Array.getElem?_eq_getElem hl, Array.getElem?_eq_getElem hr, Option.join_some,
        Option.join_some]
      split <;> simp_all

/-- The allocations of the first `i + 1` gates are those of the first `i` and of gate `i`. -/
theorem numAllocStep_take_succ {circuit : Circuit} {i : ℕ} (hi : i < circuit.size) :
    Circuit.numAllocStep (circuit.take (i + 1)) =
      Circuit.numAllocStep (circuit.take i) + circuit[i].numAllocStep := by
  rcases circuit with ⟨l⟩
  simp only [List.size_toArray] at hi
  rw [List.take_toArray, List.take_toArray, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, Circuit.numAllocStep_append_list, Circuit.numAllocStep_singleton_list]
  rfl

/-- The allocation check passes exactly when every gate reads allocated refs. -/
theorem firstUnallocatedRead_eq_none_iff [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p}
    {n : ℕ} : firstUnallocatedRead circuit σ n = none ↔ circuit.ReadsAllocated σ n := by
  obtain ⟨hsize, hmax⟩ := maxVariables_spec σ
  unfold firstUnallocatedRead
  dsimp only
  refine (Opt.foldIdx_induction (P := fun k (acc : Option (ℕ × ExprRef) × ℕ) ↦
      (acc.1 = none → acc.2 = n + Circuit.numAllocStep (circuit.take k)) ∧
      (acc.1 = none ↔ ∀ j (hj : j < circuit.size), j < k → ∀ e ∈ Gate.args circuit[j],
        VarsIn σ e (Set.Iio (n + Circuit.numAllocStep (circuit.take j))))) ?_ ?_).2.trans ?_
  · exact ⟨fun _ ↦ by simp, by simp⟩
  · rintro i hi ⟨found, alloc⟩ ⟨h1, h2⟩
    cases found with
    | some x =>
      refine ⟨nofun, ?_⟩
      simp only [reduceCtorEq, false_iff, not_forall] at h2 ⊢
      obtain ⟨j, hj, hji, h⟩ := h2
      exact ⟨j, hj, by omega, h⟩
    | none =>
      obtain rfl := h1 rfl
      dsimp only
      refine ⟨fun _ ↦ by rw [numAllocStep_take_succ hi, Nat.add_assoc], ?_⟩
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      have hprev := h2.mp rfl
      constructor
      · intro h j hj hji
        rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
        · exact hprev j hj hji
        · intro e he
          have hb := h e he
          split at hb
          · simp at hb
          · rename_i v hv
            have hlt : e < (maxVariables σ).size := (Array.getElem?_eq_some_iff.mp hv).1
            refine ⟨hsize ▸ hlt, (hmax e hlt _).mp ?_⟩
            rw [Array.getElem?_eq_getElem hlt, Option.some_inj] at hv
            simp only [hv, Option.mem_def, Option.some_inj, forall_eq']
            simpa using hb
          · rename_i hv
            have hlt : e < (maxVariables σ).size := (Array.getElem?_eq_some_iff.mp hv).1
            refine ⟨hsize ▸ hlt, (hmax e hlt _).mp ?_⟩
            rw [Array.getElem?_eq_getElem hlt, Option.some_inj] at hv
            simp [hv]
      · intro h e he hb
        have hv := h i hi (Nat.lt_succ_self i) e he
        split at hb
        · rename_i hn
          have : (maxVariables σ).size ≤ e := Array.getElem?_eq_none_iff.mp hn
          exact absurd hv.1 (Nat.not_lt.mpr (hsize ▸ this))
        · rename_i v hv'
          have hlt : e < (maxVariables σ).size := (Array.getElem?_eq_some_iff.mp hv').1
          rw [Array.getElem?_eq_getElem hlt, Option.some_inj] at hv'
          have := (hmax e hlt _).mpr hv.2
          rw [hv'] at this
          simp at this hb
          omega
        · simp at hb
  · exact ⟨fun h i hi ↦ h i hi hi, fun h j hj _ ↦ h j hj⟩

/-- A key of the store of `T` is a slot of `T`. -/
theorem mem_traceStore_iff {T : Array (ZMod p)} {k : ℕ} : k ∈ traceStore T ↔ k < T.size := by
  simp [Std.ExtTreeMap.mem_iff_isSome_getElem?, getElem?_traceStore]

/-- On inputs of size `n`, reading allocated refs is the model's well-formedness. -/
theorem readsAllocated_iff_wellFormed {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (x : Vector (ZMod p) n) :
    circuit.ReadsAllocated σ n ↔ circuit.wellFormed (traceStore x.toArray) σ n := by
  have hmem : ∀ i k, k ∈ [traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore ↔
      k < n + Circuit.numAllocStep (circuit.take i) := by
    intro i k
    rw [Circuit.mem_eval_varStore, mem_traceStore_iff, Vector.size_toArray]
    omega
  rw [Circuit.wellFormed_iff]
  constructor
  · intro h
    refine ⟨fun g hg e he ↦ ?_, fun i hi ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hg
      rw [Gate.exprs_eq_toFinset_args, List.mem_toFinset] at he
      exact (h i hi e he).1
    · rw [Gate.exprs_eq_toFinset_args, List.mem_toFinset] at he
      obtain ⟨hlt, hsub⟩ := h i hi e he
      rw [eval_eq_evalRec (e := ⦃e, σ⦄) hlt, evalRec_isSome_iff]
      exact ⟨hlt, fun v hv ↦ (hmem i v).mpr (hsub hv)⟩
    · rw [Gate.exprs_eq_toFinset_args, List.mem_toFinset] at he
      intro v hv
      rw [Circuit.eval_numAlloc]
      exact (h i hi e he).2 hv
  · rintro ⟨hrefs, hvars⟩ i hi e he
    have he' : e ∈ circuit[i].exprs := by
      rw [Gate.exprs_eq_toFinset_args, List.mem_toFinset]
      exact he
    refine ⟨hrefs _ (Array.getElem_mem hi) e he', fun v hv ↦ ?_⟩
    have := (hvars i hi).2 e he' v hv
    rwa [Circuit.eval_numAlloc] at this

/-- `foldIdx` is a fold over the elements and their indices. -/
theorem _root_.Clap.Opt.foldIdx_eq {α : Type u} {β : Type v} (as : Array α) (init : β)
    (f : β → α → ℕ → β) :
    Opt.foldIdx as init f = as.toList.zipIdx.foldl (fun acc (a, i) ↦ f acc a i) init := by
  have h := Opt.foldIdx_induction (as := as) (init := init) (f := f)
    (fun i acc ↦ acc = (as.toList.zipIdx.take i).foldl (fun acc (a, i) ↦ f acc a i) init) rfl
    fun i hi acc hacc ↦ by
      have hz : as.toList.zipIdx[i]? = some (as[i], i) := by simp [hi]
      rw [hacc, List.take_add_one, hz, List.foldl_append]
      rfl
  rw [h, List.take_of_length_le (by simp)]

end Clap.SoundComplete
