import Clap.SoundComplete.Stages.ToCs
import Clap.SoundComplete.Stages.ToWgLemmas

/-! S3, `toWg`. The witness generator writes the honest trace. -/

namespace Clap.SoundComplete

open ConstraintSystem
open EvalSt (stepOutputs)
open WitnessGenerator (runLoop)

variable {p : ℕ}

/-- The honest trace of the first `i` gates holds the outputs of each earlier gate at their
slots. -/
theorem honestTrace_take_output [Fact p.Prime] {c : Circuit} {σ : HashConsSt p} {n : ℕ}
    {x : Vector (ZMod p) n} {i : ℕ} (hi : i ≤ c.size) :
    ∀ j, j < i → ∀ (hjs : j < c.size) t (ht : t < c[j].numAllocStep),
      (honestTrace (c.take i) σ x.toArray)[Circuit.numVars (c.take j) n + outputOffset c[j] + t]? =
        some (stepOutputs c[j]
          fun e ↦ ([[traceStore x.toArray, σ, n|c.take j]ₑ.varStore, σ|e]).getD 0)[t] := by
  intro j hj hjs t ht
  obtain ⟨rest, h⟩ := honestTrace_take_prefix c σ x.toArray (Nat.succ_le_of_lt hj) hi
  rw [take_succ_eq_push hjs, honestTrace_push, Vector.size_toArray] at h
  have hsize : (honestTrace (c.take j) σ x.toArray).size = Circuit.numVars (c.take j) n := by
    rw [size_honestTrace, Vector.size_toArray]
  have hlt : outputOffset c[j] + t < (gateWitness c[j]
      fun e ↦ ([[traceStore x.toArray, σ, n|c.take j]ₑ.varStore, σ|e]).getD 0).size := by
    have := outputOffset_add_le c[j]
    rw [size_gateWitness]
    omega
  rw [h, ← hsize, Nat.add_assoc, getElem?_append_mid _ _ _ hlt, gateWitness_output _ _ ht]

/-- On a circuit whose gates read allocated refs, the loop of the witness generator writes the
honest trace. -/
theorem runLoop_honest [Fact p.Prime] {c : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : c.ReadsAllocated σ n) (x : Vector (ZMod p) n) :
    ∃ cache done, runLoop c 0 (#[], 0, x.toArray) (remapVars (offsetIdx c) n σ) =
      .ok (cache, done, honestTrace c σ x.toArray) := by
  obtain ⟨⟨cache, done, trace⟩, hrun, htr, -, -⟩ := runLoop_induction
    (σ := remapVars (offsetIdx c) n σ) (acc₀ := (#[], 0, x.toArray))
    (P := fun i acc ↦ acc.2.2 = honestTrace (c.take i) σ x.toArray ∧
      CacheSound (remapVars (offsetIdx c) n σ) acc.2.2 acc.1 ∧ acc.1.size = acc.2.1)
    ⟨by simp [honestTrace], (by intro r v h; cases h), rfl⟩ fun i hi acc hP ↦ by
      obtain ⟨cache, done, trace⟩ := acc
      obtain ⟨htr, hc, hsize⟩ := hP
      dsimp only at htr hc hsize
      subst htr
      have hx : ∀ j (hj : j < n), (honestTrace (c.take i) σ x.toArray)[j]? = some x[j] :=
        fun j hj ↦ by
          rw [honestTrace_inputs _ _ _ (by rw [Vector.size_toArray]; exact hj)]
          simp only [Vector.size_toArray, hj, getElem?_pos, Vector.getElem_toArray]
      have hop := operandsEval_of_varStore hr hi
        (varStore_take hr hx hi.le (honestTrace_take_output hi.le)) (MonotonicExt.refl _)
      obtain ⟨hvals, hc', hsize'⟩ := stepCache_operands hc hsize fun e he ↦ (hop e he).2
      refine ⟨_, runStep_witness hvals, ?_, hc'.append _, hsize'⟩
      dsimp only
      rw [take_succ_eq_push hi, honestTrace_push, Vector.size_toArray]
  dsimp only at htr
  rw [take_size_eq] at htr
  exact ⟨cache, done, by rw [hrun, htr]⟩

/-- Dropping eq0 gates keeps the honest trace. -/
theorem honestTrace_filter [Fact p.Prime] (q : Gate → Bool)
    (hq : ∀ g, q g = false → ∃ e, g = .eq0 e) (circuit : Circuit) (σ : HashConsSt p)
    (xs : Array (ZMod p)) : honestTrace (circuit.filter q) σ xs = honestTrace circuit σ xs := by
  have key : ∀ (l : List Gate) (st st' : EvalSt p) (a : Array (ZMod p)),
      st.numAlloc = st'.numAlloc → st.varStore = st'.varStore →
      ((l.filter q).foldl (fun (acc : EvalSt p × Array (ZMod p)) g ↦
          (acc.1.step g σ, acc.2 ++ gateWitness g fun e ↦ ([acc.1.varStore, σ|e]).getD 0))
        (st, a)).2 =
      (l.foldl (fun (acc : EvalSt p × Array (ZMod p)) g ↦
          (acc.1.step g σ, acc.2 ++ gateWitness g fun e ↦ ([acc.1.varStore, σ|e]).getD 0))
        (st', a)).2 := by
    intro l
    induction l with
    | nil => intro st st' a _ _; rfl
    | cons g l ih =>
      intro st st' a hn hv
      rw [List.filter_cons]
      split
      · obtain ⟨hn', hv'⟩ := step_agree hn hv g σ
        rw [List.foldl_cons, List.foldl_cons]
        dsimp only
        rw [hv]
        exact ih _ _ _ hn' hv'
      · rename_i hg
        obtain ⟨e, rfl⟩ := hq g (by simpa only [Bool.not_eq_true] using hg)
        rw [List.foldl_cons]
        dsimp only
        rw [gateWitness_eq0, Array.append_empty]
        exact ih _ _ _ hn hv
  rcases circuit with ⟨l⟩
  unfold honestTrace
  simp only [List.filter_toArray, List.foldl_toArray']
  exact key l _ _ xs rfl rfl

/-- When every gate reads allocated refs the witness generator writes the honest trace on every
input. -/
theorem toWg_run? [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (x : Vector (ZMod p) n) :
    (circuit.toWg σ n).run? x = .ok (honestTrace circuit σ x.toArray) := by
  obtain ⟨q, hq, h⟩ := run?_toWg circuit σ n x
  obtain ⟨cache, done, hrun⟩ := runLoop_honest (readsAllocated_filter q hq hr) x
  rw [h, ← offsetIdx_filter q hq circuit, hrun, honestTrace_filter q hq]
  rfl

/-- A run that succeeds starts with its inputs. -/
theorem run?_inputs [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    {x : Vector (ZMod p) n} {T : Array (ZMod p)} (h : (circuit.toWg σ n).run? x = .ok T) :
    ∀ i (hi : i < n), T[i]? = some x[i] := by
  obtain ⟨q, -, hq⟩ := run?_toWg circuit σ n x
  rw [hq] at h
  cases hrun : runLoop (circuit.filter q) 0 (#[], 0, x.toArray)
      (remapVars (offsetIdx circuit) n σ) with
  | error e =>
    rw [hrun] at h
    cases h
  | ok acc =>
    rw [hrun] at h
    obtain ⟨w, hw⟩ := runLoop_append hrun
    have hT : acc.2.2 = T := by
      cases h
      rfl
    intro i hi
    have hi' : i < x.toArray.size := by
      rw [Vector.size_toArray]
      exact hi
    rw [← hT, hw, Array.getElem?_append_left hi']
    simp only [Vector.size_toArray, hi, getElem?_pos, Vector.getElem_toArray]

end Clap.SoundComplete
