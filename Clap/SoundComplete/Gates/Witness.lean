import Clap.SoundComplete.Gates.Eq0
import Clap.SoundComplete.Gates.Share
import Clap.SoundComplete.Gates.IsZero
import Clap.SoundComplete.Gates.Num2bits
import Clap.SoundComplete.Gates.FpMul
import Clap.Compiler.Opt.UnionFind
import Clap.SoundComplete.Loops

namespace Clap.SoundComplete

open WitnessGenerator (fillCache runStep)

variable {p : ℕ}

/-- Reading the heap and then running `k` runs `k` on that heap. -/
theorem run_get_bind {α : Type} (k : HashConsSt p → ExceptT String (HashConsM p) α)
    (σ : HashConsSt p) :
    ((get : ExceptT String (HashConsM p) (HashConsSt p)) >>= k).run.run σ = (k σ).run.run σ :=
  rfl

/-- The cache `runStep` reads the operands of `g` from. -/
def stepCache (σ : HashConsSt p) (trace : Array (ZMod p)) (cache : ValueCache p) (done : ℕ)
    (g : Gate) : ValueCache p :=
  let c := fillCache σ trace cache done (argsEnd g)
  if (Gate.args g).any fun e ↦ (c[e]?).join.isNone then fillCache σ trace c 0 (argsEnd g) else c

/-- Filling an empty range leaves the cache as it is. -/
theorem fillCache_empty (σ : HashConsSt p) (s : Array (ZMod p)) (c : ValueCache p) {lo hi : ℕ}
    (h : hi ≤ lo) : fillCache σ s c lo hi = c := by
  simp [fillCache, Nat.sub_eq_zero_of_le h]

theorem argsEnd_le {g : Gate} {n : ℕ} (h : ∀ e ∈ Gate.args g, e < n) : argsEnd g ≤ n := by
  cases hm : (Gate.args g).max? with
  | none => simp [argsEnd, hm]
  | some m =>
    simp only [argsEnd, hm]
    exact h m (List.max?_mem hm)

variable [Fact p.Prime]

/-- From a cache that holds the operand values, the witness generator writes the honest witness. -/
theorem gateWitness_of_cache {cache : ValueCache p} {g : Gate} {val : ExprRef → ZMod p}
    (hc : ∀ e ∈ Gate.args g, cache[e]? = some (some (val e))) (trace : Array (ZMod p)) :
    WitnessGenerator.gateWitness cache trace g = trace ++ gateWitness g val := by
  cases g with
  | eq0 e => exact eq0_witness hc trace
  | share e => exact share_witness hc trace
  | isZero e => exact isZero_witness hc trace
  | num2bits w e => exact num2bits_witness hc trace
  | fpmul w k a b p' => exact fpMul_witness hc trace

/-- The witness reads `val` only at the operands. -/
theorem gateWitness_congr {g : Gate} {val val' : ExprRef → ZMod p}
    (h : ∀ e ∈ Gate.args g, val e = val' e) : gateWitness g val = gateWitness g val' := by
  have hc : ∀ e ∈ Gate.args g, (valCache val (argsEnd g))[e]? = some (some (val' e)) :=
    fun e he ↦ by rw [getElem?_valCache_argsEnd he, h e he]
  show WitnessGenerator.gateWitness (valCache val (argsEnd g)) #[] g = gateWitness g val'
  rw [gateWitness_of_cache hc, Array.empty_append]

/-- When its cache holds the operand values, `runStep` appends the gate's witness and keeps
the heap. -/
theorem runStep_witness {cache : ValueCache p} {done i : ℕ} {trace : Array (ZMod p)} {g : Gate}
    {σ : HashConsSt p} {val : ExprRef → ZMod p}
    (hc : ∀ e ∈ Gate.args g, (stepCache σ trace cache done g)[e]? = some (some (val e))) :
    (runStep (cache, done, trace) (g, i)).run.run σ =
      (.ok (stepCache σ trace cache done g, max done (argsEnd g), trace ++ gateWitness g val),
        σ) := by
  have hnone : ∀ e ∈ Gate.args g, ((stepCache σ trace cache done g)[e]?).join.isNone = false :=
    fun e he ↦ by rw [hc e he]; rfl
  unfold runStep
  dsimp only
  rw [run_get_bind, forIn_eq_pure, pure_bind]
  · show (pure (stepCache σ trace cache done g, max done (argsEnd g),
      WitnessGenerator.gateWitness (stepCache σ trace cache done g) trace g) :
        ExceptT String (HashConsM p) _).run.run σ = _
    rw [gateWitness_of_cache hc]
    rfl
  · intro x hx
    exact if_neg (by rw [Bool.not_eq_true]; exact hnone x hx)

/-! ### unionFind's constants -/

omit [Fact p.Prime] in
/-- A seeded ref holds the value it was seeded with. -/
theorem getElem?_seed (f : ValueCache p → ExprRef × ZMod p → ValueCache p)
    (hf : ∀ c r v, f c (r, v) = c.set! r (some v)) {e : ExprRef} {u : ZMod p} :
    ∀ (values : List (ExprRef × ZMod p)), (∀ x ∈ values, x.1 = e → x.2 = u) →
      ∀ c : ValueCache p, e < c.size → ((∃ x ∈ values, x.1 = e) ∨ c[e]? = some (some u)) →
        (values.foldl f c)[e]? = some (some u)
  | [], _, _, _, h => by
    rcases h with ⟨x, hx, _⟩ | h
    · exact absurd hx List.not_mem_nil
    · exact h
  | (r, v) :: values, hv, c, hlt, h => by
    rw [List.foldl_cons, hf, Array.set!_eq_setIfInBounds]
    refine getElem?_seed f hf values (fun x hx ↦ hv x (.tail _ hx)) _
      (by rw [Array.size_setIfInBounds]; exact hlt) ?_
    by_cases hx : ∃ x ∈ values, x.1 = e
    · exact .inl hx
    · right
      by_cases hr : r = e
      · subst hr
        rw [Array.getElem?_setIfInBounds_self_of_lt hlt]
        exact congrArg (fun x ↦ some (some x)) (hv (r, v) List.mem_cons_self rfl)
      · rw [Array.getElem?_setIfInBounds_ne hr]
        rcases h with ⟨x, hx', hxe⟩ | h
        · rcases List.mem_cons.mp hx' with rfl | hx'
          · exact absurd hxe hr
          · exact absurd ⟨x, hx', hxe⟩ hx
        · exact h

omit [Fact p.Prime] in
theorem lt_foldl_max (f : ℕ → ExprRef × ZMod p → ℕ) (hf : ∀ m r v, f m (r, v) = max m (r + 1)) :
    ∀ (m : ℕ) (values : List (ExprRef × ZMod p)) (x : ExprRef × ZMod p), x ∈ values →
      x.1 < values.foldl f m :=
  lt_foldl_max_key Prod.fst f fun m x ↦ hf m x.1 x.2

/-- unionFind's step on constant operands gives the gate's witness. -/
theorem evalGate_eq_gateWitness {g : Gate} {values : List (ExprRef × ZMod p)}
    {val : ExprRef → ZMod p} (hv : ∀ x ∈ values, x.2 = val x.1)
    (hargs : ∀ e ∈ Gate.args g, ∃ v, (e, v) ∈ values) :
    Opt.UnionFind.evalGate g values = gateWitness g val := by
  rw [← Array.empty_append (xs := gateWitness g val)]
  apply gateWitness_of_cache
  intro e he
  obtain ⟨v, hev⟩ := hargs e he
  apply getElem?_seed _ (fun _ _ _ ↦ rfl) _ (fun x hx hxe ↦ by rw [← hxe]; exact hv x hx)
  · rw [Array.size_replicate]
    exact lt_foldl_max _ (fun _ _ _ ↦ rfl) 0 _ _ hev
  · exact .inl ⟨_, hev, rfl⟩

end Clap.SoundComplete
