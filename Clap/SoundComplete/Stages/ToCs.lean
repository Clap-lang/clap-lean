import Clap.SoundComplete.Stages.ToCsLemmas

/-! S2, `toCs`. The rows of the constraint system against the model's constraints, on traces with
the slot layout. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem
open EvalSt (stepConstraint stepOutputs)

variable {p : ℕ}

/-- Every assertion of `cs` evaluates to 0 on the trace `T`. -/
def _root_.Clap.ConstraintSystem.Sat (cs : ConstraintSystem p) (T : Array (ZMod p)) : Prop :=
  ∀ e ∈ cs.eq0s, [traceStore T, cs.σ|e] = some 0

/-- Every assertion of `cs` is a ref of its heap over slots below `m`. -/
def _root_.Clap.ConstraintSystem.VarsBelow (cs : ConstraintSystem p) (m : ℕ) : Prop :=
  ∀ e ∈ cs.eq0s, VarsIn cs.σ e (Set.Iio m)

/-- The trace slot of ClapM variable `v`. -/
def varSlot (circuit : Circuit) (n v : ℕ) : ℕ :=
  if v < n then v else n + offsetIdx circuit (v - n)

/-- The inputs, then each gate's witness on the values the model gives its operands. -/
def honestTrace [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p) (xs : Array (ZMod p)) :
    Array (ZMod p) :=
  (circuit.foldl (fun (acc : EvalSt p × Array (ZMod p)) g ↦
      (acc.1.step g σ, acc.2 ++ gateWitness g fun e ↦ ([acc.1.varStore, σ|e]).getD 0))
    (⟨xs.size, traceStore xs, True⟩, xs)).2

/-- The remapped heap has the nodes of `σ` with each variable moved. -/
theorem deref_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} {r : ExprRef} :
    *ₑ⦃r, remapVars offsets n σ⦄ = (*ₑ⦃r, σ⦄).map fun e ↦ match e with
      | .c x => .c x
      | .v x => .v (if x < n then x else n + offsets (x - n))
      | .binary_op lhs rhs op => .binary_op lhs rhs op := by
  simp only [Expr.deref, remapVars, HashConsSt.ofExprs, Array.getElem?_map]
  rfl

/-- Remapping keeps the size of the heap. -/
theorem size_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} :
    (remapVars offsets n σ).size = σ.size := by
  simp only [HashConsSt.size, remapVars, HashConsSt.ofExprs, Array.size_map]

/-- A remapped ref has the `evalRec` value of the ref under the moved store. -/
theorem evalRec_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} {Γ Γ' : VarStore p} :
    ∀ e : ExprRef, (∀ x ∈ ⦃e, σ⦄.varSet, Γ'[x]? = Γ[if x < n then x else n + offsets (x - n)]?) →
      Expr.evalRec Γ ⦃e, remapVars offsets n σ⦄ = Expr.evalRec Γ' ⦃e, σ⦄ := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro h
    have hd' := deref_remapVars (offsets := offsets) (n := n) (σ := σ) (r := e)
    cases hd : *ₑ⦃e, σ⦄ with
    | none =>
      rw [hd, Option.map_none] at hd'
      rw [evalRec_eq_none_of_deref_eq_none hd', evalRec_eq_none_of_deref_eq_none hd]
    | some node =>
      rw [hd, Option.map_some] at hd'
      cases node with
      | c k => rw [evalRec_c hd', evalRec_c hd]
      | v x =>
        rw [evalRec_eq_of_deref_eq_some_v hd', evalRec_eq_of_deref_eq_some_v hd]
        exact (h x ((varSet.mem_varSet_of_deref_v hd).mpr rfl)).symm
      | binary_op l r op =>
        obtain ⟨hl, hr⟩ := lt_of_deref_eq_binOp hd
        have el := ih l hl fun x hx ↦ h x ((varSet.mem_varSet_of_deref_binOp hd).mpr (.inl hx))
        have er := ih r hr fun x hx ↦ h x ((varSet.mem_varSet_of_deref_binOp hd).mpr (.inr hx))
        cases op with
        | add =>
          rw [evalRec_eq_of_deref_eq_some_add hd', evalRec_eq_of_deref_eq_some_add hd]
          simp only [el, er]
        | sub =>
          rw [evalRec_eq_of_deref_eq_some_sub hd', evalRec_eq_of_deref_eq_some_sub hd]
          simp only [el, er]
        | mul =>
          rw [evalRec_eq_of_deref_eq_some_mul hd', evalRec_eq_of_deref_eq_some_mul hd]
          simp only [el, er]

/-- A ref of the remapped heap has the value of the ref of `σ` under a store that reads each of its
variables at the variable's new place. -/
theorem eval_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} {Γ Γ' : VarStore p}
    {e : ExprRef}
    (h : ∀ x ∈ ⦃e, σ⦄.varSet, Γ'[x]? = Γ[if x < n then x else n + offsets (x - n)]?) :
    [Γ, remapVars offsets n σ|e] = [Γ', σ|e] := by
  by_cases he : e < σ.size
  · rw [eval_eq_evalRec (e := ⦃e, remapVars offsets n σ⦄)
        (show e < (remapVars offsets n σ).size by rw [size_remapVars]; exact he),
      eval_eq_evalRec (e := ⦃e, σ⦄) he]
    exact evalRec_remapVars e h
  · rw [eval_eq_none_of_le (σ := remapVars offsets n σ) (r := e)
        (by rw [size_remapVars]; exact Nat.le_of_not_lt he),
      eval_eq_none_of_le (σ := σ) (r := e) (Nat.le_of_not_lt he)]

/-- A ref with no node has no variables. -/
theorem varSet_eq_empty_of_deref_eq_none {e : Expr p} (h : *ₑe = none) : e.varSet = ∅ := by
  unfold Expr.varSet
  split <;> simp_all

/-- The variables of a remapped ref are the moved variables of the ref. -/
theorem varSet_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} {e : ExprRef} :
    ⦃e, remapVars offsets n σ⦄.varSet =
      (fun x ↦ if x < n then x else n + offsets (x - n)) '' ⦃e, σ⦄.varSet := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have hd' := deref_remapVars (offsets := offsets) (n := n) (σ := σ) (r := e)
    cases hd : *ₑ⦃e, σ⦄ with
    | none =>
      rw [hd, Option.map_none] at hd'
      rw [varSet_eq_empty_of_deref_eq_none hd', varSet_eq_empty_of_deref_eq_none hd,
        Set.image_empty]
    | some node =>
      rw [hd, Option.map_some] at hd'
      ext y
      cases node with
      | c k => simp [varSet_eq_empty_of_deref_eq_c hd', varSet_eq_empty_of_deref_eq_c hd]
      | v x =>
        simp [varSet.mem_varSet_of_deref_v hd', varSet.mem_varSet_of_deref_v hd, eq_comm]
      | binary_op l r op =>
        obtain ⟨hl, hr⟩ := lt_of_deref_eq_binOp hd
        have hu : ⦃e, σ⦄.varSet = ⦃l, σ⦄.varSet ∪ ⦃r, σ⦄.varSet := by
          ext z
          rw [varSet.mem_varSet_of_deref_binOp hd, Set.mem_union]
        rw [varSet.mem_varSet_of_deref_binOp hd', hu, Set.image_union, Set.mem_union]
        exact or_congr (Set.ext_iff.mp (ih l hl) y) (Set.ext_iff.mp (ih r hr) y)

/-- The honest trace of a pushed gate appends the gate's witness on the model's values. -/
theorem honestTrace_push [Fact p.Prime] (c : Circuit) (g : Gate) (σ : HashConsSt p)
    (xs : Array (ZMod p)) :
    honestTrace (c.push g) σ xs = honestTrace c σ xs ++
      gateWitness g fun e ↦ ([[traceStore xs, σ, xs.size|c]ₑ.varStore, σ|e]).getD 0 := by
  unfold honestTrace
  rw [Array.foldl_push]
  have h1 := foldl_fst (F := fun (acc : EvalSt p × Array (ZMod p)) g ↦
      (acc.1.step g σ, acc.2 ++ gateWitness g fun e ↦ ([acc.1.varStore, σ|e]).getD 0))
    (f := fun st g ↦ st.step g σ) (fun _ _ ↦ rfl) c (⟨xs.size, traceStore xs, True⟩, xs)
  have h2 : c.foldl (fun st g ↦ st.step g σ) ⟨xs.size, traceStore xs, True⟩ =
      [traceStore xs, σ, xs.size|c]ₑ := rfl
  dsimp only
  rw [h1, h2]

/-- The honest trace has one value per input and per gate slot. -/
theorem size_honestTrace [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p)
    (xs : Array (ZMod p)) : (honestTrace circuit σ xs).size = circuit.numVars xs.size := by
  have h : ∀ i, i ≤ circuit.size →
      (honestTrace (circuit.take i) σ xs).size = Circuit.numVars (circuit.take i) xs.size := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [honestTrace, Circuit.numVars]
    | succ i ih =>
      intro hi
      rw [take_succ_eq_push (by omega), honestTrace_push, Array.size_append, ih (by omega),
        size_gateWitness]
      simp only [Circuit.numVars, Array.map_push, Array.sum_push, Nat.add_assoc]
  have := h circuit.size le_rfl
  rwa [take_size_eq] at this

/-- The honest trace of a prefix starts the honest trace of each longer prefix. -/
theorem honestTrace_take_prefix [Fact p.Prime] (c : Circuit) (σ : HashConsSt p)
    (xs : Array (ZMod p)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.size) :
    ∃ rest, honestTrace (c.take j) σ xs = honestTrace (c.take i) σ xs ++ rest := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨#[], Array.append_empty.symm⟩
  | succ j hij ih =>
    obtain ⟨rest, h⟩ := ih (by omega)
    rw [take_succ_eq_push (by omega), honestTrace_push, h, Array.append_assoc]
    exact ⟨_, rfl⟩

/-- The honest trace starts with the inputs. -/
theorem honestTrace_inputs [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p)
    (xs : Array (ZMod p)) {i : ℕ} (hi : i < xs.size) :
    (honestTrace circuit σ xs)[i]? = xs[i]? := by
  obtain ⟨rest, h⟩ := honestTrace_take_prefix circuit σ xs (Nat.zero_le circuit.size) le_rfl
  have h0 : honestTrace (circuit.take 0) σ xs = xs := by simp [honestTrace]
  rw [take_size_eq, h0] at h
  rw [h, Array.getElem?_append_left hi]

/-- A variable of the first `i` gates has its slot in their part of the trace. -/
theorem varSlot_lt {circuit : Circuit} {n i v : ℕ} (hi : i ≤ circuit.size)
    (hv : v < n + Circuit.numAllocStep (circuit.take i)) :
    varSlot circuit n v < Circuit.numVars (circuit.take i) n := by
  unfold varSlot Circuit.numVars
  split
  · omega
  · have := offsetIdx_lt hi (v := v - n) (by omega)
    omega

/-- Output `t` of gate `i` has the slot `t` past the gate's output offset in its block. -/
theorem varSlot_output {circuit : Circuit} {n i t : ℕ} (hi : i < circuit.size)
    (ht : t < circuit[i].numAllocStep) :
    varSlot circuit n (n + Circuit.numAllocStep (circuit.take i) + t) =
      Circuit.numVars (circuit.take i) n + outputOffset circuit[i] + t := by
  unfold varSlot Circuit.numVars
  rw [if_neg (by omega), show n + Circuit.numAllocStep (circuit.take i) + t - n =
    Circuit.numAllocStep (circuit.take i) + t by omega, offsetIdx_output hi ht]
  omega

/-- If the trace starts with `x` and holds each earlier gate's outputs at their slots then every
variable of the first `i` gates has the value of its slot. -/
theorem varStore_take {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {x : Vector (ZMod p) n} {T : Array (ZMod p)}
    (hx : ∀ i (hi : i < n), T[i]? = some x[i]) {i : ℕ} (hi : i ≤ circuit.size)
    (hout : ∀ j, j < i → ∀ (hjs : j < circuit.size) t (ht : t < circuit[j].numAllocStep),
      T[Circuit.numVars (circuit.take j) n + outputOffset circuit[j] + t]? =
        some (stepOutputs circuit[j]
          fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take j]ₑ.varStore, σ|e]).getD 0)[t]) :
    ∀ v < n + Circuit.numAllocStep (circuit.take i),
      [traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore[v]? = T[varSlot circuit n v]? := by
  induction i with
  | zero =>
    intro v hv
    have hv' : v < n := by simpa using hv
    have h0 : [traceStore x.toArray, σ, n|circuit.take 0]ₑ.varStore = traceStore x.toArray := by
      simp [Circuit.eval]
    rw [h0, getElem?_traceStore, varSlot, if_pos hv', hx v hv']
    simp only [Vector.size_toArray, hv', getElem?_pos, Vector.getElem_toArray]
  | succ i ih =>
    intro v hv
    have hi' : i < circuit.size := by omega
    rw [numAllocStep_take_succ hi'] at hv
    rw [take_succ_eq_push hi', eval_push, EvalSt.step_eq fun e he ↦ eval_operand hr x hi' he]
    by_cases hlt : v < n + Circuit.numAllocStep (circuit.take i)
    · rw [getElem?_alloc_of_lt
        (by rw [EvalSt.numAlloc_addConstraint, Circuit.eval_numAlloc]; exact hlt)]
      exact ih (by omega) (fun j hj ↦ hout j (by omega)) v hlt
    · obtain ⟨t, rfl⟩ : ∃ t, v = n + Circuit.numAllocStep (circuit.take i) + t :=
        ⟨v - (n + Circuit.numAllocStep (circuit.take i)), by omega⟩
      have ht : t < circuit[i].numAllocStep := by omega
      rw [getElem?_alloc_eq (by simp) ht, varSlot_output hi' ht, hout i (by omega) hi' t ht]

/-- If every variable of the first `i` gates has the value of its slot then each operand of
gate `i` has its model value on the trace. -/
theorem operandsEval_of_varStore {circuit : Circuit} {σ σ' : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {x : Vector (ZMod p) n} {T : Array (ZMod p)} {i : ℕ}
    (hi : i < circuit.size)
    (hst : ∀ v < n + Circuit.numAllocStep (circuit.take i),
      [traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore[v]? = T[varSlot circuit n v]?)
    (hx : MonotonicExt (remapVars (offsetIdx circuit) n σ) σ') :
    OperandsEval (traceStore T) σ' circuit[i]
      fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0 := by
  intro e he
  obtain ⟨hlt, hsub⟩ := hr i hi e he
  refine HasVal.mono ⟨by rw [size_remapVars]; exact hlt, ?_⟩ hx
  rw [eval_remapVars (Γ' := [traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore) fun y hy ↦ by
    rw [hst y (hsub hy), getElem?_traceStore]
    rfl]
  exact eval_operand hr x hi he

/-- If the rows of `toCs` hold on a trace that starts with `x` then the model's constraints hold at
`x` and each variable has the value of its slot. -/
theorem toCs_sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {x : Vector (ZMod p) n} {T : Array (ZMod p)}
    (hx : ∀ i (hi : i < n), T[i]? = some x[i])
    (hs : (circuit.toCs σ n).Sat T) :
    [traceStore x.toArray, σ, n|circuit]ₑ.constraints ∧
      ∀ v < n + Circuit.numAllocStep circuit,
        [traceStore x.toArray, σ, n|circuit]ₑ.varStore[v]? = T[varSlot circuit n v]? := by
  obtain ⟨σs, rows, h0, hN, hrun, hmono, hmem⟩ := toCs_blocks circuit σ n
  have key : ∀ i, i ≤ circuit.size → [traceStore x.toArray, σ, n|circuit.take i]ₑ.constraints ∧
      ∀ j, j < i → ∀ (hjs : j < circuit.size) t (ht : t < circuit[j].numAllocStep),
        T[Circuit.numVars (circuit.take j) n + outputOffset circuit[j] + t]? =
          some (stepOutputs circuit[j]
            fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take j]ₑ.varStore, σ|e]).getD 0)[t] := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨by simp [Circuit.eval], fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ i ih =>
      intro hi
      have hi' : i < circuit.size := by omega
      obtain ⟨hc, hout⟩ := ih (by omega)
      have hx0 : MonotonicExt (remapVars (offsetIdx circuit) n σ) (σs i) :=
        h0 ▸ hmono 0 i (Nat.zero_le i) (by omega)
      have hop := operandsEval_of_varStore hr hi' (varStore_take hr hx (by omega) hout) hx0
      have hrefs : ∀ y ∈ Gate.args circuit[i], y < (σs i).size := fun y hy ↦
        hx0.lt_size (by rw [size_remapVars]; exact (hr i hi' y hy).1)
      have hrows : RowsHold (traceStore T) (σs (i + 1)) (rows i) := by
        intro c hc'
        have hcN := hs c ((hmem c).mpr ⟨i, hi', hc'⟩)
        rw [← hN, eval_eq_some_of_wellFormed_of_isPrefixOf
          (((gate_valid (hrun i hi')).2.2 hrefs).1 c hc')
          (hmono (i + 1) circuit.size (by omega) le_rfl)] at hcN
        exact hcN
      obtain ⟨hcon, hslots⟩ := gate_sound (hrun i hi') (traceStore T) _ hop hrows
      refine ⟨?_, fun j hj hjs t ht ↦ ?_⟩
      · rw [take_succ_eq_push hi', eval_push, EvalSt.step_eq fun e he ↦ eval_operand hr x hi' he,
          EvalSt.constraints_alloc, EvalSt.constraints_addConstraint]
        exact ⟨hc, hcon⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hout j hj hjs t ht
        · rw [← getElem?_traceStore]
          exact hslots t ht
  obtain ⟨hc, hout⟩ := key circuit.size le_rfl
  have hst := varStore_take hr hx le_rfl hout
  rw [take_size_eq] at hc hst
  exact ⟨hc, hst⟩

/-- The honest trace has gate `i`'s witness right after the honest trace of the first `i` gates. -/
theorem honestTrace_block [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    {x : Vector (ZMod p) n} {i : ℕ} (hi : i < circuit.size) :
    ∃ rest, honestTrace circuit σ x.toArray = honestTrace (circuit.take i) σ x.toArray ++
      gateWitness circuit[i]
        (fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0) ++
      rest := by
  obtain ⟨rest, h⟩ := honestTrace_take_prefix circuit σ x.toArray (Nat.succ_le_of_lt hi) le_rfl
  rw [take_size_eq, take_succ_eq_push hi, honestTrace_push, Vector.size_toArray] at h
  exact ⟨rest, h⟩

/-- If the model's constraints hold at `x` then the rows of `toCs` hold on the honest trace. -/
theorem toCs_complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {x : Vector (ZMod p) n}
    (hc : [traceStore x.toArray, σ, n|circuit]ₑ.constraints) :
    (circuit.toCs σ n).Sat (honestTrace circuit σ x.toArray) := by
  obtain ⟨σs, rows, h0, hN, hrun, hmono, hmem⟩ := toCs_blocks circuit σ n
  have hsize : ∀ i, (honestTrace (circuit.take i) σ x.toArray).size =
      Circuit.numVars (circuit.take i) n := fun i ↦ by
    rw [size_honestTrace, Vector.size_toArray]
  have hout : ∀ j (hjs : j < circuit.size) t (ht : t < circuit[j].numAllocStep),
      (honestTrace circuit σ x.toArray)[Circuit.numVars (circuit.take j) n +
        outputOffset circuit[j] + t]? =
        some (stepOutputs circuit[j]
          fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take j]ₑ.varStore, σ|e]).getD 0)[t] := by
    intro j hjs t ht
    obtain ⟨rest, h⟩ := honestTrace_block (x := x) (σ := σ) hjs
    have hlt : outputOffset circuit[j] + t < (gateWitness circuit[j]
        fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take j]ₑ.varStore, σ|e]).getD 0).size := by
      have := outputOffset_add_le circuit[j]
      rw [size_gateWitness]
      omega
    rw [h, ← hsize j, Nat.add_assoc, getElem?_append_mid _ _ _ hlt, gateWitness_output _ _ ht]
  have hxT : ∀ i (hi : i < n), (honestTrace circuit σ x.toArray)[i]? = some x[i] := fun i hi ↦ by
    rw [honestTrace_inputs _ _ _ (by rw [Vector.size_toArray]; exact hi)]
    simp only [Vector.size_toArray, hi, getElem?_pos, Vector.getElem_toArray]
  intro c hcm
  obtain ⟨i, hi, hci⟩ := (hmem c).mp hcm
  have hx0 : MonotonicExt (remapVars (offsetIdx circuit) n σ) (σs i) :=
    h0 ▸ hmono 0 i (Nat.zero_le i) hi.le
  have hop := operandsEval_of_varStore hr hi
    (varStore_take hr hxT hi.le fun j _ hjs t ht ↦ hout j hjs t ht) hx0
  have hcon : stepConstraint circuit[i]
      fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0 := by
    have h1 := constraints_take_of_le (Nat.succ_le_of_lt hi) le_rfl
      (by rw [take_size_eq]; exact hc)
    rw [take_succ_eq_push hi, eval_push] at h1
    exact (EvalSt.constraints_step_iff.mp h1).2.2
  have hslots : SlotsHold (traceStore (honestTrace circuit σ x.toArray))
      (Circuit.numVars (circuit.take i) n) (gateWitness circuit[i]
        fun e ↦ ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0) := by
    intro j hj
    obtain ⟨rest, h⟩ := honestTrace_block (x := x) (σ := σ) hi
    rw [getElem?_traceStore, h, ← hsize i, getElem?_append_mid _ _ _ hj,
      Array.getElem?_eq_getElem hj]
  have hrows := gate_complete (hrun i hi) _ _ hop hcon hslots
  rw [← hN]
  exact hrows.mono (hmono (i + 1) circuit.size (by omega) le_rfl) c hci

/-- The assertions of `toCs` are refs of its heap over the trace slots. -/
theorem toCs_varsBelow [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) : (circuit.toCs σ n).VarsBelow (circuit.numVars n) := by
  obtain ⟨σs, rows, h0, hN, hrun, hmono, hmem⟩ := toCs_blocks circuit σ n
  intro c hc
  obtain ⟨i, hi, hci⟩ := (hmem c).mp hc
  have hx0 : MonotonicExt (σs 0) (σs i) := hmono 0 i (Nat.zero_le i) hi.le
  have hrefs : ∀ y ∈ Gate.args circuit[i], y < (σs i).size := fun y hy ↦
    hx0.lt_size (by rw [h0, size_remapVars]; exact (hr i hi y hy).1)
  obtain ⟨hlt, hloc⟩ := (gate_valid (hrun i hi)).2.2 hrefs
  have hB : Circuit.numVars (circuit.take (i + 1)) n ≤ circuit.numVars n := by
    have := numVars_take_le (circuit := circuit) (Nat.succ_le_of_lt hi) le_rfl n
    rwa [take_size_eq] at this
  rw [← hN]
  refine VarsIn.mono ⟨hlt c hci, fun y hy ↦ ?_⟩ (hmono (i + 1) circuit.size (by omega) le_rfl)
  rw [Set.mem_Iio]
  rcases hloc c hci y hy with ⟨-, hy2⟩ | ⟨a, ha, hya⟩
  · rw [← numVars_take_succ hi] at hy2
    exact Nat.lt_of_lt_of_le hy2 hB
  · obtain ⟨halt, hasub⟩ := hr i hi a ha
    have hwf : a < (σs 0).size := by rw [h0, size_remapVars]; exact halt
    rw [varSet.varSet_mk_eq_of_prefix hwf hx0, h0, varSet_remapVars] at hya
    obtain ⟨z, hz, rfl⟩ := hya
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (varSlot_lt hi.le (hasub hz))
      (numVars_take_le (Nat.le_succ i) (by omega) n)) hB

/-- A ref up to the evaluated one that is in the heap is in the cache. -/
theorem lt_size_evalWithCache_of_le {Γ : VarStore p} {cache : ValueCache p} {e : Expr p}
    {r : ℕ} (hr : r ≤ e.ref) (hσ : r < e.σ.size) :
    r < (Expr.evalWithCache Γ cache e).size := by
  fun_induction Expr.evalWithCache Γ cache e with
  | case1 _ h => exact Nat.lt_of_le_of_lt hr h
  | case2 _ _ hnone => exact Nat.lt_of_lt_of_le hσ (Array.getElem?_eq_none_iff.mp hnone)
  | case3 _ _ _ _ _ ih => exact ih

/-- The cache up to `m` holds the value of every ref of the heap up to `m`. -/
theorem getElem?_evalWithCache_of_le {Γ : VarStore p} {σ : HashConsSt p} {m r : ℕ}
    (hr : r ≤ m) :
    (Expr.evalWithCache Γ #[] ⦃m, σ⦄)[r]? = if r < σ.size then some [Γ, σ|r] else none := by
  split
  · rename_i hσ
    have hlt := lt_size_evalWithCache_of_le (Γ := Γ) (cache := #[]) (e := ⦃m, σ⦄) hr hσ
    rw [Array.getElem?_eq_getElem hlt,
      getElem_evalWithCache (Γ := Γ) (cache := #[]) (e := ⦃m, σ⦄)
        (fun r hr ↦ absurd hr (Nat.not_lt_zero r)) r hlt]
    exact congrArg some (eval_eq_evalRec (e := ⦃r, σ⦄) hσ).symm
  · rename_i hσ
    have hle := size_evalWithCache_le (Γ := Γ) (cache := #[]) (e := ⦃m, σ⦄) (Nat.zero_le _)
    exact Array.getElem?_eq_none (by simp only at hle; omega)

/-- `run` and `runSpec` agree. -/
theorem run_eq_runSpec (cs : ConstraintSystem p) (T : Array (ZMod p)) :
    cs.run T = cs.runSpec T := by
  unfold ConstraintSystem.run ConstraintSystem.runSpec
  cases hm : cs.eq0s.max? with
  | none => simp [Array.max?_eq_none_iff.mp hm]
  | some m =>
    have hle : ∀ e ∈ cs.eq0s, e ≤ m := (Array.max?_eq_some_iff.mp hm).2
    dsimp only
    rw [Bool.eq_iff_iff, Array.all_eq_true', Array.all_eq_true']
    refine forall₂_congr fun e he ↦ ?_
    rw [getElem?_evalWithCache_of_le (hle e he)]
    split
    · simp
    · rename_i hσ
      rw [eval_eq_none_of_le (not_lt.mp hσ)]
      simp

end Clap.SoundComplete
