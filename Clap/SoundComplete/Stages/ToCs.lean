import Clap.SoundComplete.Stages.FrontEnd

/-! S2, `toCs`. The rows of the constraint system against the model's constraints, on traces with
the slot layout. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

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

/-- If the rows of `toCs` hold on a trace that starts with `x` then the model's constraints hold at
`x` and each variable has the value of its slot. -/
theorem toCs_sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {x : Vector (ZMod p) n} {T : Array (ZMod p)}
    (hT : T.size = circuit.numVars n) (hx : ∀ i (hi : i < n), T[i]? = some x[i])
    (hs : (circuit.toCs σ n).Sat T) :
    [traceStore x.toArray, σ, n|circuit]ₑ.constraints ∧
      ∀ v < n + Circuit.numAllocStep circuit,
        [traceStore x.toArray, σ, n|circuit]ₑ.varStore[v]? = T[varSlot circuit n v]? := by
  sorry

/-- If the model's constraints hold at `x` then the rows of `toCs` hold on the honest trace. -/
theorem toCs_complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) {x : Vector (ZMod p) n}
    (hc : [traceStore x.toArray, σ, n|circuit]ₑ.constraints) :
    (circuit.toCs σ n).Sat (honestTrace circuit σ x.toArray) := by
  sorry

/-- The assertions of `toCs` are refs of its heap over the trace slots. -/
theorem toCs_varsBelow [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) : (circuit.toCs σ n).VarsBelow (circuit.numVars n) := by
  sorry

/-- The honest trace has one value per input and per gate slot. -/
theorem size_honestTrace [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p)
    (xs : Array (ZMod p)) : (honestTrace circuit σ xs).size = circuit.numVars xs.size := by
  sorry

/-- The honest trace starts with the inputs. -/
theorem honestTrace_inputs [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p)
    (xs : Array (ZMod p)) {i : ℕ} (hi : i < xs.size) :
    (honestTrace circuit σ xs)[i]? = xs[i]? := by
  sorry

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
