import Clap.SoundComplete.Stages.FrontEnd
import Clap.Model.Ref.ToCs
import Clap.SoundComplete.Gates.Eq0
import Clap.SoundComplete.Gates.Share
import Clap.SoundComplete.Gates.IsZero
import Clap.SoundComplete.Gates.Num2bits
import Clap.SoundComplete.Gates.FpMul

/-! The fold arm of `toCs` with its gate lemmas, the slot layout, the model's store and the
fold's blocks. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### The fold arm -/

/-- The fold arm of `toCs` for one gate. -/
def buildGate (g : Gate) (cs : Array ExprRef) (s : ℕ) : HashConsM p (Array ExprRef × ℕ) :=
  match g with
  | .eq0 e => ConstraintSystem.eq0 cs s e
  | .share e => return (← ConstraintSystem.share cs s e).2
  | .isZero e => return (← ConstraintSystem.isZero cs s e).2
  | .num2bits w e => return (← ConstraintSystem.num2bits cs s w e).2
  | .fpmul w k a b p' => return (← ConstraintSystem.fpMul cs s w k a b p').2

/-- `toCs` folds `buildGate` over the gates from the remapped heap. -/
theorem toCs_eq (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) :
    circuit.toCs σ n =
      ⟨((circuit.foldlM (fun acc g ↦ buildGate g acc.1 acc.2) (#[], n)).run
          (remapVars (offsetIdx circuit) n σ)).1.1,
        ((circuit.foldlM (fun acc g ↦ buildGate g acc.1 acc.2) (#[], n)).run
          (remapVars (offsetIdx circuit) n σ)).2⟩ := rfl

/-- A builder followed by a projection runs as the builder with its result projected. -/
theorem run_snd {α β : Type} (m : HashConsM p (α × β)) (σ : HashConsSt p) :
    (do return (← m).2 : HashConsM p β).run σ = ((m.run σ).1.2, (m.run σ).2) := rfl

/-- A run of the projected builder gives the run of the builder. -/
theorem run_of_run_snd {α β : Type} {m : HashConsM p (α × β)} {σ σ' : HashConsSt p} {b : β}
    (h : (do return (← m).2 : HashConsM p β).run σ = (b, σ')) :
    m.run σ = (((m.run σ).1.1, b), σ') := by
  rw [run_snd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

variable {σ σ' : HashConsSt p} {s s' : ℕ} {rows : Array ExprRef}

/-- Called with rows `cs`, the gate appends its rows to them. -/
theorem gate_frame {g : Gate} (hrun : (buildGate g #[] s).run σ = ((rows, s'), σ'))
    (cs : Array ExprRef) : (buildGate g cs s).run σ = ((cs ++ rows, s'), σ') := by
  cases g with
  | eq0 e => exact eq0_frame hrun cs
  | share e => exact (run_snd _ _).trans (by rw [share_frame (run_of_run_snd hrun) cs])
  | isZero e => exact (run_snd _ _).trans (by rw [isZero_frame (run_of_run_snd hrun) cs])
  | num2bits w e => exact (run_snd _ _).trans (by rw [num2bits_frame (run_of_run_snd hrun) cs])
  | fpmul w k a b p' => exact (run_snd _ _).trans (by rw [fpMul_frame (run_of_run_snd hrun) cs])

/-- If the operands have values `val` and the rows hold then the step holds. -/
theorem gate_sound [Fact p.Prime] {g : Gate} (hrun : (buildGate g #[] s).run σ = ((rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) : GateSound Γ σ σ' s g val rows := by
  cases g with
  | eq0 e => exact eq0_sound hrun Γ val
  | share e => exact share_sound (run_of_run_snd hrun) Γ val
  | isZero e => exact isZero_sound (run_of_run_snd hrun) Γ val
  | num2bits w e => exact num2bits_sound (run_of_run_snd hrun) Γ val
  | fpmul w k a b p' => exact fpMul_sound (run_of_run_snd hrun) Γ val

/-- If the operands have values `val`, the step's constraint holds and the slots hold the witness
then the rows hold. -/
theorem gate_complete [Fact p.Prime] {g : Gate}
    (hrun : (buildGate g #[] s).run σ = ((rows, s'), σ')) (Γ : VarStore p)
    (val : ExprRef → ZMod p) : GateComplete Γ σ σ' s g val rows := by
  cases g with
  | eq0 e => exact eq0_complete hrun Γ val
  | share e => exact share_complete (run_of_run_snd hrun) Γ val
  | isZero e => exact isZero_complete (run_of_run_snd hrun) Γ val
  | num2bits w e => exact num2bits_complete (run_of_run_snd hrun) Γ val
  | fpmul w k a b p' => exact fpMul_complete (run_of_run_snd hrun) Γ val

/-- The gate extends the heap and takes its slots, and its rows read its slots and operands. -/
theorem gate_valid {g : Gate} (hrun : (buildGate g #[] s).run σ = ((rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + gateSlots g ∧
      ((∀ x ∈ Gate.args g, x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + gateSlots g) ∨ ∃ a ∈ Gate.args g, x ∈ ⦃a, σ⦄.varSet) := by
  cases g with
  | eq0 e => exact eq0_valid hrun
  | share e => exact share_valid (run_of_run_snd hrun)
  | isZero e => exact isZero_valid (run_of_run_snd hrun)
  | num2bits w e => exact num2bits_valid (run_of_run_snd hrun)
  | fpmul w k a b p' => exact fpMul_valid (run_of_run_snd hrun)

/-! ### Prefixes of the circuit -/

/-- The first `i + 1` elements are the first `i` with element `i` pushed. -/
theorem take_succ_eq_push {α : Type} {as : Array α} {i : ℕ} (hi : i < as.size) :
    as.take (i + 1) = (as.take i).push as[i] := by
  rcases as with ⟨l⟩
  simp only [List.size_toArray] at hi
  rw [List.take_toArray, List.take_toArray, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.getElem_toArray, List.push_toArray]

/-- Taking every element gives the array. -/
theorem take_size_eq {α : Type} (as : Array α) : as.take as.size = as := by
  rw [Array.take_eq_extract, Array.extract_size]

/-- The slots of the first `i + 1` gates are those of the first `i` and of gate `i`. -/
theorem gateSlots_take_succ {circuit : Circuit} {i : ℕ} (hi : i < circuit.size) :
    ((circuit.take (i + 1)).map gateSlots).sum =
      ((circuit.take i).map gateSlots).sum + gateSlots circuit[i] := by
  rw [take_succ_eq_push hi, Array.map_push, Array.sum_push]

/-- The trace of the first `i + 1` gates has the slots of the first `i` and of gate `i`. -/
theorem numVars_take_succ {circuit : Circuit} {i : ℕ} (hi : i < circuit.size) (n : ℕ) :
    Circuit.numVars (circuit.take (i + 1)) n =
      Circuit.numVars (circuit.take i) n + gateSlots circuit[i] := by
  simp only [Circuit.numVars, gateSlots_take_succ hi, Nat.add_assoc]

/-- A longer prefix has at least the slots of a shorter one. -/
theorem numVars_take_le {circuit : Circuit} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ circuit.size)
    (n : ℕ) : Circuit.numVars (circuit.take i) n ≤ Circuit.numVars (circuit.take j) n := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    rw [numVars_take_succ (by omega)]
    exact Nat.le_add_right_of_le (ih (by omega))

/-! ### The slot layout -/

/-- A gate's outputs end inside its block. -/
theorem outputOffset_add_le (g : Gate) : outputOffset g + g.numAllocStep ≤ gateSlots g := by
  cases g with
  | fpmul w k a b p' =>
    simp only [outputOffset, Gate.numAllocStep, gateSlots, fpMul.numAllocStep,
      num2bits.numAllocStep, isZero.numAllocStep]
    split
    · subst k
      simp
    · have h1 : 3 * k * w + k * (1 + w) + k ≤ k * 6 * w + k * (2 + 1) + k := by
        nlinarith [Nat.zero_le (k * w)]
      omega
  | _ => simp [outputOffset, Gate.numAllocStep, gateSlots, eq0.numAllocStep, share.numAllocStep,
      isZero.numAllocStep, num2bits.numAllocStep]

/-- Output `t` of gate `i` of a list sits `t` past the gate's output offset in its block. -/
theorem offsetIdx_output_list (l : List Gate) {i : ℕ} (hi : i < l.length) {t : ℕ}
    (ht : t < l[i].numAllocStep) :
    offsetIdx ⟨l⟩ (((l.take i).map Gate.numAllocStep).sum + t) =
      ((l.take i).map gateSlots).sum + outputOffset l[i] + t := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons g l ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getElem_cons_zero]
      rw [offsetIdx_cons, if_pos ht]
    | succ i =>
      simp only [List.getElem_cons_succ] at ht
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have hi' : i < l.length := Nat.lt_of_succ_lt_succ hi
      rw [offsetIdx_cons, if_neg (by omega), show g.numAllocStep +
        ((l.take i).map Gate.numAllocStep).sum + t - g.numAllocStep =
          ((l.take i).map Gate.numAllocStep).sum + t by omega, ih hi' ht]
      omega

/-- Output `t` of gate `i` sits `t` past the gate's output offset in its block. -/
theorem offsetIdx_output {circuit : Circuit} {i : ℕ} (hi : i < circuit.size) {t : ℕ}
    (ht : t < circuit[i].numAllocStep) :
    offsetIdx circuit (Circuit.numAllocStep (circuit.take i) + t) =
      ((circuit.take i).map gateSlots).sum + outputOffset circuit[i] + t := by
  rcases circuit with ⟨l⟩
  simp only [List.size_toArray] at hi
  simp only [List.getElem_toArray] at ht ⊢
  simp only [List.take_toArray, Circuit.numAllocStep, List.map_toArray, List.sum_toArray]
  exact offsetIdx_output_list l hi ht

/-- Each variable of the first `i` gates sits below their slots. -/
theorem offsetIdx_lt {circuit : Circuit} {i : ℕ} (hi : i ≤ circuit.size) {v : ℕ}
    (hv : v < Circuit.numAllocStep (circuit.take i)) :
    offsetIdx circuit v < ((circuit.take i).map gateSlots).sum := by
  induction i generalizing v with
  | zero => simp at hv
  | succ i ih =>
    have hi' : i < circuit.size := by omega
    rw [numAllocStep_take_succ hi'] at hv
    rw [gateSlots_take_succ hi']
    by_cases hlt : v < Circuit.numAllocStep (circuit.take i)
    · exact Nat.lt_add_right _ (ih (by omega) hlt)
    · obtain ⟨t, rfl⟩ : ∃ t, v = Circuit.numAllocStep (circuit.take i) + t :=
        ⟨v - Circuit.numAllocStep (circuit.take i), by omega⟩
      rw [offsetIdx_output hi' (by omega)]
      have := outputOffset_add_le circuit[i]
      omega

/-! ### The model -/

/-- The model's state after a pushed gate is the step from the state before it. -/
theorem eval_push {Γ : VarStore p} {σ : HashConsSt p} {m : ℕ} {c : Circuit} {g : Gate} :
    [Γ, σ, m|c.push g]ₑ = [[Γ, σ, m|c]ₑ, σ|g]ₛ := by
  simp only [Circuit.eval, Circuit.evalInOrder, Array.foldl_push]

/-- `alloc` stores its value `t` at `numAlloc + t`. -/
theorem getElem?_alloc_eq {st : EvalSt p} {k : ℕ} {vals : Vector (ZMod p) k} {v t : ℕ}
    (hv : v = st.numAlloc + t) (ht : t < k) : (st.alloc vals).varStore[v]? = some vals[t] := by
  subst hv
  rw [EvalSt.varStore_alloc]
  have hl : st.varStore.insertMany (((Vector.range k).map (· + st.numAlloc)).zip vals) =
      st.varStore.insertMany (((Vector.range k).map (· + st.numAlloc)).zip vals).toList :=
    Std.ExtTreeMap.insertMany_vector_list
      (list := (((Vector.range k).map (· + st.numAlloc)).zip vals).toList)
      (h_list := Vector.size_toArray _)
  rw [hl]
  apply Std.ExtTreeMap.getElem?_insertMany_list_of_mem (k := t + st.numAlloc)
    (by rw [Nat.add_comm]; exact Std.ReflCmp.compare_self)
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp
    omega
  · rw [List.mem_iff_getElem]
    exact ⟨t, by simpa using ht, by simp⟩

/-- `alloc` keeps the store below `numAlloc`. -/
theorem getElem?_alloc_of_lt {st : EvalSt p} {k : ℕ} {vals : Vector (ZMod p) k} {v : ℕ}
    (hv : v < st.numAlloc) : (st.alloc vals).varStore[v]? = st.varStore[v]? := by
  rw [EvalSt.varStore_alloc]
  apply Std.ExtTreeMap.getElem?_insertMany_eq_getElem?_of_neq
  intro x hx
  have := (Vector.of_mem_zip hx).1
  simp only [Vector.mem_map, Vector.mem_range] at this
  omega

/-- The constraints of a longer prefix give those of a shorter one. -/
theorem constraints_take_of_le {Γ : VarStore p} {σ : HashConsSt p} {m : ℕ} {circuit : Circuit}
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ circuit.size)
    (h : [Γ, σ, m|circuit.take j]ₑ.constraints) : [Γ, σ, m|circuit.take i]ₑ.constraints := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hij ih =>
    rw [take_succ_eq_push (by omega), eval_push] at h
    exact ih (by omega) (EvalSt.constraints_step_iff.mp h).1

/-- An operand of gate `i` has a value in the model's store after the first `i` gates. -/
theorem eval_operand {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (x : Vector (ZMod p) n) {i : ℕ} (hi : i < circuit.size)
    {e : ExprRef} (he : e ∈ Gate.args circuit[i]) :
    [[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e] =
      some ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e].getD 0) := by
  obtain ⟨hlt, hsub⟩ := hr i hi e he
  have hs : ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).isSome := by
    rw [eval_isSome_iff hlt]
    intro v hv
    have := hsub hv
    rw [Set.mem_Iio] at this
    rw [Circuit.mem_eval_varStore, mem_traceStore_iff, Vector.size_toArray]
    omega
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  rw [hy]
  rfl

/-- When the first component steps on its own, the first component of the fold is the fold of
that step. -/
theorem foldl_fst {α β γ : Type} {F : β × γ → α → β × γ} {f : β → α → β}
    (hF : ∀ acc a, (F acc a).1 = f acc.1 a) (c : Array α) (init : β × γ) :
    (c.foldl F init).1 = c.foldl f init.1 := by
  rcases c with ⟨l⟩
  simp only [List.foldl_toArray']
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, ih, hF]

/-! ### The fold of `toCs` -/

/-- The fold of `toCs` runs `buildGate` gate by gate, each from the heap the gates before it
leave. -/
theorem toCs_blocks (circuit : Circuit) (σ : HashConsSt p) (n : ℕ) :
    ∃ (σs : ℕ → HashConsSt p) (rows : ℕ → Array ExprRef),
      σs 0 = remapVars (offsetIdx circuit) n σ ∧ σs circuit.size = (circuit.toCs σ n).σ ∧
      (∀ i (hi : i < circuit.size),
        (buildGate circuit[i] #[] (Circuit.numVars (circuit.take i) n)).run (σs i) =
          ((rows i, Circuit.numVars (circuit.take (i + 1)) n), σs (i + 1))) ∧
      (∀ i j, i ≤ j → j ≤ circuit.size → MonotonicExt (σs i) (σs j)) ∧
      ∀ c, c ∈ (circuit.toCs σ n).eq0s ↔ ∃ i < circuit.size, c ∈ rows i := by
  let F : Array ExprRef × ℕ → Gate → HashConsM p (Array ExprRef × ℕ) :=
    fun acc g ↦ buildGate g acc.1 acc.2
  let run : ℕ → (Array ExprRef × ℕ) × HashConsSt p := fun i ↦
    ((circuit.take i).foldlM F (#[], n)).run (remapVars (offsetIdx circuit) n σ)
  let σs : ℕ → HashConsSt p := fun i ↦ (run i).2
  let rows : ℕ → Array ExprRef := fun i ↦ if hi : i < circuit.size then
    ((buildGate circuit[i] #[] (Circuit.numVars (circuit.take i) n)).run (σs i)).1.1 else #[]
  have hstep : ∀ i (hi : i < circuit.size),
      run (i + 1) = (buildGate circuit[i] (run i).1.1 (run i).1.2).run (σs i) := by
    intro i hi
    show ((circuit.take (i + 1)).foldlM F (#[], n)).run _ = _
    rw [take_succ_eq_push hi, Array.foldlM_push]
    rfl
  have hgate : ∀ i (hi : i < circuit.size), (run i).1.2 = Circuit.numVars (circuit.take i) n →
      (buildGate circuit[i] #[] (Circuit.numVars (circuit.take i) n)).run (σs i) =
          ((rows i, Circuit.numVars (circuit.take (i + 1)) n), σs (i + 1)) ∧
        run (i + 1) = (((run i).1.1 ++ rows i, Circuit.numVars (circuit.take (i + 1)) n),
          σs (i + 1)) := by
    intro i hi hc
    rcases hb : (buildGate circuit[i] #[] (Circuit.numVars (circuit.take i) n)).run (σs i) with
      ⟨⟨rw, s'⟩, σ'⟩
    have hrows : rows i = rw := by simp only [rows, dif_pos hi, hb]
    have hs' : s' = Circuit.numVars (circuit.take (i + 1)) n := by
      rw [(gate_valid hb).2.1, numVars_take_succ hi]
    have hr1 : run (i + 1) = (((run i).1.1 ++ rw, s'), σ') := by
      rw [hstep i hi, hc]
      exact gate_frame hb _
    have hσ : σs (i + 1) = σ' := by
      show (run (i + 1)).2 = σ'
      rw [hr1]
    rw [hrows, ← hs', hσ, hr1]
    exact ⟨rfl, rfl⟩
  have hcount : ∀ i, i ≤ circuit.size → (run i).1.2 = Circuit.numVars (circuit.take i) n := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [run, Circuit.numVars]
      rfl
    | succ i ih =>
      intro hi
      rw [((hgate i (by omega)) (ih (by omega))).2]
  have hmem : ∀ i, i ≤ circuit.size → ∀ c, c ∈ (run i).1.1 ↔ ∃ j < i, c ∈ rows j := by
    intro i
    induction i with
    | zero =>
      intro _ c
      simp [run]
      exact Array.not_mem_empty c
    | succ i ih =>
      intro hi c
      rw [((hgate i (by omega)) (hcount i (by omega))).2, Array.mem_append, ih (by omega)]
      constructor
      · rintro (⟨j, hj, hc⟩ | hc)
        · exact ⟨j, by omega, hc⟩
        · exact ⟨i, by omega, hc⟩
      · rintro ⟨j, hj, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact .inl ⟨j, hj, hc⟩
        · exact .inr hc
  have hfin : run circuit.size =
      (circuit.foldlM F (#[], n)).run (remapVars (offsetIdx circuit) n σ) := by
    show ((circuit.take circuit.size).foldlM F (#[], n)).run _ = _
    rw [take_size_eq]
  refine ⟨σs, rows, by simp [σs, run]; rfl, ?_, fun i hi ↦ (hgate i hi (hcount i hi.le)).1, ?_,
    ?_⟩
  · show (run circuit.size).2 = _
    rw [hfin]
    rfl
  · intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact MonotonicExt.refl _
    | succ j hij ih =>
      exact (ih (by omega)).trans (gate_valid (hgate j (by omega) (hcount j (by omega))).1).1
  · intro c
    rw [← hmem circuit.size le_rfl c, hfin]
    rfl

end Clap.SoundComplete
