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

/-- Slot `i` of the store of `T` holds `T[i]`. -/
theorem getElem?_traceStore (T : Array (ZMod p)) (i : ℕ) : (traceStore T)[i]? = T[i]? := by
  sorry

/-- A ref of the remapped heap has the value of the ref of `σ` under a store that reads each of its
variables at the variable's new place. -/
theorem eval_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} {Γ Γ' : VarStore p}
    {e : ExprRef}
    (h : ∀ x ∈ ⦃e, σ⦄.varSet, Γ'[x]? = Γ[if x < n then x else n + offsets (x - n)]?) :
    [Γ, remapVars offsets n σ|e] = [Γ', σ|e] := by
  sorry

/-- The variables of a remapped ref are the moved variables of the ref. -/
theorem varSet_remapVars {offsets : ℕ → ℕ} {n : ℕ} {σ : HashConsSt p} {e : ExprRef} :
    ⦃e, remapVars offsets n σ⦄.varSet =
      (fun x ↦ if x < n then x else n + offsets (x - n)) '' ⦃e, σ⦄.varSet := by
  sorry

/-- `run` and `runSpec` agree. -/
theorem run_eq_runSpec (cs : ConstraintSystem p) (T : Array (ZMod p)) :
    cs.run T = cs.runSpec T := by
  sorry

end Clap.SoundComplete
