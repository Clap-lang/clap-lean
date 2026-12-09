import Clap.SoundComplete.Stages.ToCsLemmas
import Clap.SoundComplete.Gates.Witness

/-! The loop and the step of the witness generator, its cache of node values, and the eq0 gates
that `toWg` drops. -/

namespace Clap.SoundComplete

open ConstraintSystem
open WitnessGenerator (fillCache runStep runLoop)

variable {p : ℕ}

/-! ### The loop and the step -/

/-- A loop whose every step yields or fails, keeping the state, ends the same way. -/
theorem forIn_ok_or_error {α ε σ : Type} (l : List α)
    (f : α → PUnit → ExceptT ε (StateM σ) (ForInStep PUnit)) (s : σ)
    (hf : ∀ a, (f a PUnit.unit).run.run s = (.ok (.yield PUnit.unit), s) ∨
      ∃ e, (f a PUnit.unit).run.run s = (.error e, s)) :
    (forIn l PUnit.unit f).run.run s = (.ok PUnit.unit, s) ∨
      ∃ e, (forIn l PUnit.unit f).run.run s = (.error e, s) := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases hf a with h | ⟨e, h⟩
    · simp only [ExceptT.run_bind, StateT.run_bind, h]
      exact ih
    · simp only [ExceptT.run_bind, StateT.run_bind, h]
      exact .inr ⟨e, rfl⟩

/-- A loop that yields or fails, followed by `pure v`, succeeds only with `v` and its state. -/
theorem bind_pure_ok {ε σ α : Type} {x : ExceptT ε (StateM σ) PUnit} {v a : α} {s s' : σ}
    (h : (x >>= fun _ ↦ pure v).run.run s = (.ok a, s'))
    (hx : x.run.run s = (.ok PUnit.unit, s) ∨ ∃ e, x.run.run s = (.error e, s)) :
    s' = s ∧ a = v := by
  rcases hx with hx | ⟨e, hx⟩
  · rw [ExceptT.run_bind, StateT.run_bind, hx] at h
    change ((Except.ok v, s) : Except ε α × σ) = (Except.ok a, s') at h
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · rw [ExceptT.run_bind, StateT.run_bind, hx] at h
    change ((Except.error e, s) : Except ε α × σ) = (Except.ok a, s') at h
    simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h

/-- A step that succeeds keeps the heap and appends the gate's witness read from `stepCache`. -/
theorem runStep_ok [Fact p.Prime] {cache : ValueCache p} {done i : ℕ} {trace : Array (ZMod p)}
    {g : Gate} {σ σ' : HashConsSt p} {acc : ValueCache p × ℕ × Array (ZMod p)}
    (h : (runStep (cache, done, trace) (g, i)).run.run σ = (.ok acc, σ')) :
    σ' = σ ∧ acc = (stepCache σ trace cache done g, max done (argsEnd g),
      WitnessGenerator.gateWitness (stepCache σ trace cache done g) trace g) := by
  unfold runStep at h
  dsimp only at h
  rw [run_get_bind] at h
  exact bind_pure_ok h (forIn_ok_or_error _ _ σ fun a ↦ by
    split_ifs <;> first | exact .inr ⟨_, rfl⟩ | exact .inl rfl)

/-- The witness generator only appends to the trace it gets. -/
theorem gateWitness_append [Fact p.Prime] (cache : ValueCache p) (trace : Array (ZMod p))
    (g : Gate) :
    WitnessGenerator.gateWitness cache trace g =
      trace ++ WitnessGenerator.gateWitness cache #[] g := by
  cases g with
  | eq0 e => simp only [WitnessGenerator.gateWitness, WitnessGenerator.eq0, Array.append_empty]
  | share e =>
    simp only [WitnessGenerator.gateWitness, WitnessGenerator.share, Array.push_eq_append,
      Array.empty_append]
  | isZero e =>
    simp only [WitnessGenerator.gateWitness, WitnessGenerator.isZeroUnsafe, Array.empty_append]
  | num2bits w e =>
    simp only [WitnessGenerator.gateWitness, WitnessGenerator.num2bitsUnsafe, Array.empty_append]
  | fpmul w k a b p' => exact fpMulUnsafe_append cache trace w a b p'

/-- A property that each successful step keeps, on a heap that stays the same, holds where the loop
ends. -/
theorem runLoop_induction [Fact p.Prime] {c : Circuit} {σ : HashConsSt p}
    (P : ℕ → ValueCache p × ℕ × Array (ZMod p) → Prop) {acc₀ : ValueCache p × ℕ × Array (ZMod p)}
    (h0 : P 0 acc₀)
    (hs : ∀ i (hi : i < c.size) acc, P i acc →
      ∃ acc', (runStep acc (c[i], i)).run.run σ = (.ok acc', σ) ∧ P (i + 1) acc') :
    ∃ acc, runLoop c 0 acc₀ σ = .ok acc ∧ P c.size acc := by
  have key : ∀ k i acc, c.size - i = k → i ≤ c.size → P i acc →
      ∃ acc', runLoop c i acc σ = .ok acc' ∧ P c.size acc' := by
    intro k
    induction k with
    | zero =>
      intro i acc hk hi hp
      rw [runLoop, dif_neg (by omega)]
      exact ⟨acc, rfl, by rwa [show c.size = i by omega]⟩
    | succ k ih =>
      intro i acc hk hi hp
      obtain ⟨acc', hstep, hp'⟩ := hs i (by omega) acc hp
      rw [runLoop, dif_pos (by omega), hstep]
      exact ih (i + 1) acc' (by omega) (by omega) hp'
  exact key _ 0 acc₀ rfl (Nat.zero_le _) h0

/-- A loop that succeeds ends with a trace that extends the one it started with. -/
theorem runLoop_append [Fact p.Prime] {c : Circuit} {i : ℕ}
    {acc acc' : ValueCache p × ℕ × Array (ZMod p)} {σ : HashConsSt p}
    (h : runLoop c i acc σ = .ok acc') : ∃ w, acc'.2.2 = acc.2.2 ++ w := by
  have key : ∀ k i (acc acc' : ValueCache p × ℕ × Array (ZMod p)) σ, c.size - i = k →
      runLoop c i acc σ = .ok acc' → ∃ w, acc'.2.2 = acc.2.2 ++ w := by
    intro k
    induction k with
    | zero =>
      intro i acc acc' σ hk h
      rw [runLoop, dif_neg (by omega)] at h
      cases h
      exact ⟨#[], Array.append_empty.symm⟩
    | succ k ih =>
      intro i acc acc' σ hk h
      obtain ⟨cache, done, trace⟩ := acc
      rw [runLoop, dif_pos (by omega)] at h
      split at h
      next acc1 σ1 hstep =>
        obtain ⟨-, rfl⟩ := runStep_ok hstep
        obtain ⟨w, hw⟩ := ih (i + 1) _ acc' σ1 (by omega) h
        refine ⟨WitnessGenerator.gateWitness (stepCache σ trace cache done c[i]) #[] c[i] ++ w, ?_⟩
        rw [hw, gateWitness_append, Array.append_assoc]
      next => cases h
  exact key _ i acc acc' σ rfl h

/-! ### The cache -/

/-- A loop in `Id` whose body always yields is a fold of the yielded values. -/
theorem forIn_id_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, ∃ b', f a b = .yield b') :
    forIn l init f = l.foldl (fun b a ↦ (f a b).value) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b', hb⟩ := hf a init
    rw [List.forIn_cons, List.foldl_cons, hb]
    exact ih b'

/-- The value `fillCache` stores for ref `r`. -/
def nodeValue (σ : HashConsSt p) (s : Array (ZMod p)) (c : ValueCache p) (r : ℕ) :
    Option (ZMod p) :=
  match σ.exprs[r]? with
  | some (.c k) => some k
  | some (.v i) => s[i]?
  | some (.binary_op lhs rhs op) =>
    let f : ZMod p → ZMod p → ZMod p := match op with
      | .add => (· + ·)
      | .sub => (· - ·)
      | .mul => (· * ·)
    f <$> (c[lhs]?).join <*> (c[rhs]?).join
  | none => none

/-- One iteration of `fillCache`. -/
def fillStep (σ : HashConsSt p) (s : Array (ZMod p)) (c : ValueCache p) (r : ℕ) : ValueCache p :=
  if (c[r]?).join.isNone then
    if r < c.size then c.set! r (nodeValue σ s c r) else c.push (nodeValue σ s c r)
  else c

/-- `fillCache` is a fold of `fillStep` over the range. -/
theorem fillCache_eq_foldl (σ : HashConsSt p) (s : Array (ZMod p)) (c : ValueCache p)
    (lo hi : ℕ) :
    fillCache σ s c lo hi = (List.range' lo (hi - lo)).foldl (fillStep σ s) c := by
  unfold fillCache
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [forIn_id_eq_foldl]
  · simp only [bind_pure, Id.run]
    congr 1
    · funext b r
      unfold fillStep nodeValue
      split <;> rfl
    · simp only [Nat.add_sub_cancel, Nat.div_one]
  · intro r c
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

section fillStep

variable {σ : HashConsSt p} {s : Array (ZMod p)} {c : ValueCache p} {r : ℕ}

/-- `fillStep` at `r` grows the cache to cover `r`. -/
theorem size_fillStep (hr : r ≤ c.size) : (fillStep σ s c r).size = max c.size (r + 1) := by
  unfold fillStep
  by_cases hn : (c[r]?).join.isNone
  · rw [if_pos hn]
    by_cases hlt : r < c.size
    · rw [if_pos hlt, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      omega
    · rw [if_neg hlt, Array.size_push]
      omega
  · rw [if_neg hn]
    have hlt : r < c.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hn
      exact hn rfl
    omega

/-- `fillStep` at `r` keeps every other entry. -/
theorem getElem?_fillStep_ne (hr : r ≤ c.size) {j : ℕ} (hj : j ≠ r) :
    (fillStep σ s c r)[j]? = c[j]? := by
  unfold fillStep
  by_cases hn : (c[r]?).join.isNone
  · rw [if_pos hn]
    by_cases hlt : r < c.size
    · rw [if_pos hlt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hj)]
    · rw [if_neg hlt, Array.getElem?_push, if_neg (by omega)]
  · rw [if_neg hn]

/-- `fillStep` at `r` stores the node's value when the entry holds none. -/
theorem getElem?_fillStep_self (hr : r ≤ c.size) :
    (fillStep σ s c r)[r]? =
      if (c[r]?).join.isNone then some (nodeValue σ s c r) else c[r]? := by
  unfold fillStep
  by_cases hn : (c[r]?).join.isNone
  · rw [if_pos hn, if_pos hn]
    by_cases hlt : r < c.size
    · rw [if_pos hlt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt]
    · rw [if_neg hlt, Array.getElem?_push, if_pos (by omega)]
  · rw [if_neg hn, if_neg hn]

end fillStep

/-- Every value the cache holds is the value of its ref on the trace. -/
def CacheSound (σ : HashConsSt p) (s : Array (ZMod p)) (c : ValueCache p) : Prop :=
  ∀ r v, c[r]? = some (some v) → [traceStore s, σ|r] = some v

/-- A combination of two options that has a value keeps it when each option keeps its value. -/
theorem seq_map_eq_some {α β γ : Type} {f : α → β → γ} {x x' : Option α} {y y' : Option β}
    {v : γ} (hx : ∀ a, x = some a → x' = some a) (hy : ∀ b, y = some b → y' = some b)
    (h : f <$> x <*> y = some v) : f <$> x' <*> y' = some v := by
  cases x with
  | none => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b =>
      rw [hx a rfl, hy b rfl]
      exact h

/-- The value `fillCache` computes from a sound cache is the value of the ref on the trace. -/
theorem nodeValue_sound {σ : HashConsSt p} {s : Array (ZMod p)} {c : ValueCache p}
    (hc : CacheSound σ s c) {r : ℕ} {v : ZMod p} (h : nodeValue σ s c r = some v) :
    [traceStore s, σ|r] = some v := by
  unfold nodeValue at h
  split at h
  next k hd =>
    rw [eval_eq_evalRec (e := ⦃r, σ⦄) (Array.getElem?_eq_some_iff.mp hd).1,
      evalRec_c (e := ⦃r, σ⦄) hd]
    exact h
  next i hd =>
    rw [eval_eq_evalRec (e := ⦃r, σ⦄) (Array.getElem?_eq_some_iff.mp hd).1,
      evalRec_eq_of_deref_eq_some_v (e := ⦃r, σ⦄) hd, getElem?_traceStore]
    exact h
  next l r' op hd =>
    have hlt : r < σ.size := (Array.getElem?_eq_some_iff.mp hd).1
    obtain ⟨hl, hr⟩ := lt_of_deref_eq_binOp (σ := σ) (e := r) hd
    have hsub : ∀ e, e < r → ∀ a, (c[e]?).join = some a →
        Expr.evalRec (traceStore s) ⦃e, σ⦄ = some a := fun e he a ha ↦ by
      rw [← eval_eq_evalRec (e := ⦃e, σ⦄) (Nat.lt_trans he hlt)]
      exact hc e a (Option.join_eq_some_iff.mp ha)
    rw [eval_eq_evalRec (e := ⦃r, σ⦄) hlt]
    cases op
    · rw [evalRec_eq_of_deref_eq_some_add (e := ⦃r, σ⦄) hd]
      exact seq_map_eq_some (hsub l hl) (hsub r' hr) h
    · rw [evalRec_eq_of_deref_eq_some_sub (e := ⦃r, σ⦄) hd]
      exact seq_map_eq_some (hsub l hl) (hsub r' hr) h
    · rw [evalRec_eq_of_deref_eq_some_mul (e := ⦃r, σ⦄) hd]
      exact seq_map_eq_some (hsub l hl) (hsub r' hr) h
  next => cases h

/-- From a cache that holds every value below `r`, `fillCache` computes the value of `r`. -/
theorem nodeValue_complete {σ : HashConsSt p} {s : Array (ZMod p)} {c : ValueCache p} {r : ℕ}
    (hc : ∀ e a, e < r → [traceStore s, σ|e] = some a → c[e]? = some (some a)) {v : ZMod p}
    (h : [traceStore s, σ|r] = some v) : nodeValue σ s c r = some v := by
  have hlt := lt_of_eval_eq_some h
  rw [eval_eq_evalRec (e := ⦃r, σ⦄) hlt] at h
  unfold nodeValue
  split
  next k hd =>
    rw [evalRec_c (e := ⦃r, σ⦄) hd] at h
    exact h
  next i hd =>
    rw [evalRec_eq_of_deref_eq_some_v (e := ⦃r, σ⦄) hd, getElem?_traceStore] at h
    exact h
  next l r' op hd =>
    obtain ⟨hl, hr⟩ := lt_of_deref_eq_binOp (σ := σ) (e := r) hd
    have hsub : ∀ e, e < r → ∀ a, Expr.evalRec (traceStore s) ⦃e, σ⦄ = some a →
        (c[e]?).join = some a := fun e he a ha ↦ by
      rw [← eval_eq_evalRec (e := ⦃e, σ⦄) (Nat.lt_trans he hlt)] at ha
      rw [hc e a he ha]
      rfl
    cases op
    · rw [evalRec_eq_of_deref_eq_some_add (e := ⦃r, σ⦄) hd] at h
      exact seq_map_eq_some (hsub l hl) (hsub r' hr) h
    · rw [evalRec_eq_of_deref_eq_some_sub (e := ⦃r, σ⦄) hd] at h
      exact seq_map_eq_some (hsub l hl) (hsub r' hr) h
    · rw [evalRec_eq_of_deref_eq_some_mul (e := ⦃r, σ⦄) hd] at h
      exact seq_map_eq_some (hsub l hl) (hsub r' hr) h
  next hd =>
    rw [evalRec_eq_none_of_deref_eq_none (e := ⦃r, σ⦄) hd] at h
    cases h

section fill

variable {σ : HashConsSt p} {s : Array (ZMod p)}

/-- `fillStep` keeps a cache sound. -/
theorem fillStep_sound {c : ValueCache p} {r : ℕ} (hr : r ≤ c.size) (hc : CacheSound σ s c) :
    CacheSound σ s (fillStep σ s c r) := by
  intro j v hj
  by_cases hjr : j = r
  · subst hjr
    rw [getElem?_fillStep_self hr] at hj
    split at hj
    · exact nodeValue_sound hc (Option.some.inj hj)
    · exact hc j v hj
  · rw [getElem?_fillStep_ne hr hjr] at hj
    exact hc j v hj

/-- `fillStep` at `r` on a sound cache that holds every value below `r` holds every value up to
`r`. -/
theorem fillStep_complete {c : ValueCache p} {r : ℕ} (hr : r ≤ c.size) (hc : CacheSound σ s c)
    (hcc : ∀ e a, e < r → [traceStore s, σ|e] = some a → c[e]? = some (some a)) :
    ∀ e a, e < r + 1 → [traceStore s, σ|e] = some a → (fillStep σ s c r)[e]? = some (some a) := by
  intro e a he hv
  by_cases her : e = r
  · subst her
    rw [getElem?_fillStep_self hr]
    split
    · rw [nodeValue_complete hcc hv]
    · rename_i hn
      cases hj : (c[e]?).join with
      | none => rw [hj] at hn; exact absurd rfl hn
      | some w =>
        have hce := Option.join_eq_some_iff.mp hj
        rw [hce, Option.some.inj ((hc e w hce).symm.trans hv)]
  · rw [getElem?_fillStep_ne hr her]
    exact hcc e a (by omega) hv

/-- The size of a fold of `fillStep` from at most the cache size. -/
theorem size_foldl_fillStep :
    ∀ (k lo : ℕ) (c : ValueCache p), lo ≤ c.size →
      ((List.range' lo k).foldl (fillStep σ s) c).size = max c.size (lo + k)
  | 0, lo, c, hlo => by
    rw [List.range'_zero, List.foldl_nil]
    omega
  | k + 1, lo, c, hlo => by
    rw [List.range'_succ, List.foldl_cons,
      size_foldl_fillStep k (lo + 1) _ (by rw [size_fillStep hlo]; omega), size_fillStep hlo]
    omega

/-- A fold of `fillStep` from at most the cache size keeps it sound. -/
theorem foldl_fillStep_sound :
    ∀ (k lo : ℕ) (c : ValueCache p), lo ≤ c.size → CacheSound σ s c →
      CacheSound σ s ((List.range' lo k).foldl (fillStep σ s) c)
  | 0, _, _, _, hc => hc
  | k + 1, lo, c, hlo, hc => by
    rw [List.range'_succ, List.foldl_cons]
    exact foldl_fillStep_sound k (lo + 1) _ (by rw [size_fillStep hlo]; omega)
      (fillStep_sound hlo hc)

/-- A fold of `fillStep` from `lo` on a sound cache that holds every value below `lo` holds every
value below its end. -/
theorem foldl_fillStep_complete :
    ∀ (k lo : ℕ) (c : ValueCache p), lo ≤ c.size → CacheSound σ s c →
      (∀ e a, e < lo → [traceStore s, σ|e] = some a → c[e]? = some (some a)) →
      ∀ e a, e < lo + k → [traceStore s, σ|e] = some a →
        ((List.range' lo k).foldl (fillStep σ s) c)[e]? = some (some a)
  | 0, _, _, _, _, hcc => fun e a he hv ↦ hcc e a he hv
  | k + 1, lo, c, hlo, hc, hcc => fun e a he hv ↦ by
    rw [List.range'_succ, List.foldl_cons]
    exact foldl_fillStep_complete k (lo + 1) _ (by rw [size_fillStep hlo]; omega)
      (fillStep_sound hlo hc) (fillStep_complete hlo hc hcc) e a (by omega) hv

/-- Filling from at most the cache size covers the range. -/
theorem size_fillCache {c : ValueCache p} {lo hi : ℕ} (hlo : lo ≤ c.size) :
    (fillCache σ s c lo hi).size = max c.size hi := by
  rw [fillCache_eq_foldl, size_foldl_fillStep (hi - lo) lo c hlo]
  omega

/-- Filling from at most the cache size keeps it sound. -/
theorem fillCache_sound {c : ValueCache p} {lo hi : ℕ} (hlo : lo ≤ c.size)
    (hc : CacheSound σ s c) : CacheSound σ s (fillCache σ s c lo hi) := by
  rw [fillCache_eq_foldl]
  exact foldl_fillStep_sound (hi - lo) lo c hlo hc

/-- Refilling a sound cache from 0 holds the value of every ref below `hi` that has one. -/
theorem fillCache_complete {c : ValueCache p} {hi : ℕ} (hc : CacheSound σ s c) {r : ℕ}
    {v : ZMod p} (hr : r < hi) (h : [traceStore s, σ|r] = some v) :
    (fillCache σ s c 0 hi)[r]? = some (some v) := by
  rw [fillCache_eq_foldl, Nat.sub_zero]
  exact foldl_fillStep_complete hi 0 c (Nat.zero_le _) hc
    (fun e _ he _ ↦ absurd he (Nat.not_lt_zero e)) r v (by omega) h

end fill

/-- A value read from the slots of `s` stays when slots are appended. -/
theorem eval_append {σ : HashConsSt p} {s : Array (ZMod p)} {r : ExprRef} {v : ZMod p}
    (h : [traceStore s, σ|r] = some v) (w : Array (ZMod p)) :
    [traceStore (s ++ w), σ|r] = some v := by
  have hlt := lt_of_eval_eq_some h
  have h' := h
  rw [eval_eq_evalRec (e := ⦃r, σ⦄) hlt] at h'
  have hvars := (wellFormed_mem_varStore_of_evalRec_eq_some h').2
  rw [← h]
  apply eval_eq_of_varStore_eq_at_varSet (e := ⦃r, σ⦄) hlt
  intro x hx
  rw [getElem?_traceStore, getElem?_traceStore,
    Array.getElem?_append_left (mem_traceStore_iff.mp (hvars x hx))]

/-- A sound cache stays sound when slots are appended to the trace. -/
theorem CacheSound.append {σ : HashConsSt p} {s : Array (ZMod p)} {c : ValueCache p}
    (hc : CacheSound σ s c) (w : Array (ZMod p)) : CacheSound σ (s ++ w) c :=
  fun r v h ↦ eval_append (hc r v h) w

/-- When the operands have values on the trace, the cache of `runStep` holds them, stays sound
and covers the operands. -/
theorem stepCache_operands {σ : HashConsSt p} {s : Array (ZMod p)} {cache : ValueCache p}
    {done : ℕ} {g : Gate} {val : ExprRef → ZMod p} (hc : CacheSound σ s cache)
    (hsize : cache.size = done) (hv : ∀ e ∈ Gate.args g, [traceStore s, σ|e] = some (val e)) :
    (∀ e ∈ Gate.args g, (stepCache σ s cache done g)[e]? = some (some (val e))) ∧
      CacheSound σ s (stepCache σ s cache done g) ∧
      (stepCache σ s cache done g).size = max done (argsEnd g) := by
  have h1 := fillCache_sound (σ := σ) (s := s) (hi := argsEnd g) (Nat.le_of_eq hsize.symm) hc
  have hs1 := size_fillCache (σ := σ) (s := s) (hi := argsEnd g) (Nat.le_of_eq hsize.symm)
  unfold stepCache
  dsimp only
  split
  · refine ⟨fun e he ↦ fillCache_complete h1 (lt_argsEnd he) (hv e he),
      fillCache_sound (Nat.zero_le _) h1, ?_⟩
    rw [size_fillCache (Nat.zero_le _), hs1, hsize]
    omega
  · rename_i hm
    refine ⟨fun e he ↦ ?_, h1, by rw [hs1, hsize]⟩
    cases hj : ((fillCache σ s cache done (argsEnd g))[e]?).join with
    | none => exact absurd (List.any_eq_true.mpr ⟨e, he, by rw [hj]; rfl⟩) hm
    | some w =>
      have hce := Option.join_eq_some_iff.mp hj
      rw [hce, Option.some.inj ((h1 e w hce).symm.trans (hv e he))]

/-! ### The eq0 filter -/

/-- toWg's loop runs over the gates without eq0, on the remapped heap, from the inputs. -/
theorem run?_toWg [Fact p.Prime] (circuit : Circuit) (σ : HashConsSt p) (n : ℕ)
    (x : Vector (ZMod p) n) :
    ∃ q : Gate → Bool, (∀ g, q g = false → ∃ e, g = .eq0 e) ∧
      (circuit.toWg σ n).run? x = (runLoop (circuit.filter q) 0 (#[], 0, x.toArray)
        (remapVars (offsetIdx circuit) n σ)).map (·.2.2) := by
  refine ⟨fun g ↦ match g with | .eq0 _ => false | _ => true, fun g hg ↦ ?_, ?_⟩
  · cases g with
    | eq0 e => exact ⟨e, rfl⟩
    | _ => simp only [Bool.true_eq_false] at hg
  · unfold WitnessGenerator.run?
    rw [Array.emptyWithCapacity_eq, Array.append_eq_append, Array.append_empty]
    rfl

/-- The slot table of a list of gates ignores its eq0 gates. -/
theorem offsetIdx_filter_list (q : Gate → Bool) (hq : ∀ g, q g = false → ∃ e, g = .eq0 e) :
    ∀ l : List Gate, offsetIdx ⟨l.filter q⟩ = offsetIdx ⟨l⟩
  | [] => rfl
  | g :: l => by
    funext i
    rw [List.filter_cons, offsetIdx_cons]
    split
    · rw [offsetIdx_cons, offsetIdx_filter_list q hq l]
    · rename_i h
      obtain ⟨e, rfl⟩ := hq g (by simpa only [Bool.not_eq_true] using h)
      simp [offsetIdx_filter_list q hq l, Gate.numAllocStep, gateSlots, eq0.numAllocStep]

/-- The slot table ignores the eq0 gates. -/
theorem offsetIdx_filter (q : Gate → Bool) (hq : ∀ g, q g = false → ∃ e, g = .eq0 e)
    (circuit : Circuit) : offsetIdx (circuit.filter q) = offsetIdx circuit := by
  rcases circuit with ⟨l⟩
  rw [List.filter_toArray]
  exact offsetIdx_filter_list q hq l

/-- The allocations of a cons are those of its head and of its tail. -/
theorem numAllocStep_cons (g : Gate) (l : List Gate) :
    Circuit.numAllocStep ⟨g :: l⟩ = g.numAllocStep + Circuit.numAllocStep ⟨l⟩ := by
  rw [show (⟨g :: l⟩ : Circuit) = ⟨[g] ++ l⟩ from rfl, Circuit.numAllocStep_append_list,
    Circuit.numAllocStep_singleton_list]

/-- A cons reads allocated refs when its head reads the inputs and its tail reads what the head
leaves. -/
theorem readsAllocated_cons {g : Gate} {l : List Gate} {σ : HashConsSt p} {n : ℕ} :
    Circuit.ReadsAllocated ⟨g :: l⟩ σ n ↔ (∀ e ∈ Gate.args g, VarsIn σ e (Set.Iio n)) ∧
      Circuit.ReadsAllocated ⟨l⟩ σ (n + g.numAllocStep) := by
  have htake : ∀ i, Circuit.numAllocStep ((⟨g :: l⟩ : Circuit).take (i + 1)) =
      g.numAllocStep + Circuit.numAllocStep ((⟨l⟩ : Circuit).take i) := fun i ↦ by
    rw [List.take_toArray, List.take_toArray, List.take_succ_cons, numAllocStep_cons]
  unfold Circuit.ReadsAllocated
  constructor
  · intro h
    refine ⟨fun e he ↦ ?_, fun i hi e he ↦ ?_⟩
    · have := h 0 (Nat.succ_pos _) e he
      simpa only [Array.extract_zero, Circuit.numAllocStep_nil, Nat.add_zero] using this
    · have := h (i + 1) (Nat.succ_lt_succ hi) e he
      rwa [htake, ← Nat.add_assoc] at this
  · rintro ⟨h0, h⟩ i hi e he
    cases i with
    | zero =>
      simpa only [Array.extract_zero, Circuit.numAllocStep_nil, Nat.add_zero] using h0 e he
    | succ i =>
      rw [htake, ← Nat.add_assoc]
      exact h i (Nat.lt_of_succ_lt_succ hi) e he

/-- Dropping eq0 gates from a list keeps every gate reading allocated refs. -/
theorem readsAllocated_filter_list (q : Gate → Bool) (hq : ∀ g, q g = false → ∃ e, g = .eq0 e)
    {σ : HashConsSt p} :
    ∀ (l : List Gate) (n : ℕ), Circuit.ReadsAllocated ⟨l⟩ σ n →
      Circuit.ReadsAllocated ⟨l.filter q⟩ σ n
  | [], _, h => h
  | g :: l, n, h => by
    rw [readsAllocated_cons] at h
    rw [List.filter_cons]
    split
    · rw [readsAllocated_cons]
      exact ⟨h.1, readsAllocated_filter_list q hq l _ h.2⟩
    · rename_i hg
      obtain ⟨e, rfl⟩ := hq g (by simpa only [Bool.not_eq_true] using hg)
      have := readsAllocated_filter_list q hq l _ h.2
      rwa [Gate.numAllocStep_eq0, Nat.add_zero] at this

/-- Dropping eq0 gates keeps every gate reading allocated refs. -/
theorem readsAllocated_filter (q : Gate → Bool) (hq : ∀ g, q g = false → ∃ e, g = .eq0 e)
    {circuit : Circuit} {σ : HashConsSt p} {n : ℕ} (hr : circuit.ReadsAllocated σ n) :
    Circuit.ReadsAllocated (circuit.filter q) σ n := by
  rcases circuit with ⟨l⟩
  rw [List.filter_toArray]
  exact readsAllocated_filter_list q hq l n hr

/-- Two states that agree on the counter and the store agree after a step. -/
theorem step_agree {st st' : EvalSt p} (hn : st.numAlloc = st'.numAlloc)
    (hv : st.varStore = st'.varStore) (g : Gate) (σ : HashConsSt p) :
    (st.step g σ).numAlloc = (st'.step g σ).numAlloc ∧
      (st.step g σ).varStore = (st'.step g σ).varStore := by
  obtain ⟨a, Γ, c⟩ := st
  obtain ⟨a', Γ', c'⟩ := st'
  dsimp only at hn hv
  subst hn hv
  exact ⟨by rw [EvalSt.step_numAlloc, EvalSt.step_numAlloc], by cases g <;> rfl⟩

end Clap.SoundComplete
