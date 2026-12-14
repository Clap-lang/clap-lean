import Clap.Compiler.Loops
import Batteries.Lean.Except
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs

/-! Facts about the compiler's loops, `forIn`, `mapM` and `Except`. -/

namespace Clap.SoundComplete

universe u v w

/-! ### Loops over arrays -/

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

/-- An invariant that every step of `foldIdx` keeps gives what it implies at the end. -/
theorem foldIdx_of_inv {α β : Type} {as : Array α} {init : β} {f : β → α → ℕ → β}
    {Q : β → Prop} (P : ℕ → β → Prop) (h0 : P 0 init)
    (hs : ∀ i (hi : i < as.size) acc, P i acc → P (i + 1) (f acc as[i] i))
    (hQ : ∀ acc, P as.size acc → Q acc) : Q (Opt.foldIdx as init f) :=
  hQ _ (Opt.foldIdx_induction P h0 hs)

/-- A property that every step of `foldIdx` keeps holds at its end. -/
theorem foldIdx_inv {α β : Type} (Q : β → Prop) {as : Array α} {init : β} {f : β → α → ℕ → β}
    (h0 : Q init) (hs : ∀ i (hi : i < as.size) acc, Q acc → Q (f acc as[i] i)) :
    Q (Opt.foldIdx as init f) :=
  Opt.foldIdx_induction (fun _ ↦ Q) h0 hs

/-- `mapLoop` is `map`. -/
theorem _root_.Clap.Opt.mapLoop_eq {α : Type u} {β : Type v} (as : Array α) (f : α → β) :
    Opt.mapLoop as f = as.map f := by
  have h := Opt.foldIdx_induction (as := as) (init := (.emptyWithCapacity as.size : Array β))
    (f := fun out a _ ↦ out.push (f a)) (fun i out ↦ out.toList = (as.toList.take i).map f)
    (by simp) fun i hi out hout ↦ by simp [hout, List.take_add_one, hi]
  rw [Opt.mapLoop, ← Array.toList_inj, h, List.take_of_length_le (by simp), Array.toList_map]

/-- `b` is in `mapLoop as f` exactly when it is `f a` for some `a` in `as`. -/
theorem _root_.Clap.Opt.mem_mapLoop {α β : Type} {as : Array α} {f : α → β} {b : β} :
    b ∈ Opt.mapLoop as f ↔ ∃ a ∈ as, f a = b := by
  rw [Opt.mapLoop_eq]
  exact Array.mem_map

/-- Modifying the entries at distinct indices applies `f` once to each and keeps the rest. -/
theorem getElem?_foldl_modify (f : ℕ → ℕ) :
    ∀ (ws : List ℕ) (c : Array ℕ), ws.Nodup → ∀ k : ℕ,
      (ws.foldl (fun c i ↦ c.modify i f) c)[k]? = if k ∈ ws then c[k]?.map f else c[k]?
  | [], c, _, k => by simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | i :: ws, c, h, k => by
    rw [List.nodup_cons] at h
    rw [List.foldl_cons, getElem?_foldl_modify f ws _ h.2 k]
    simp only [Array.getElem?_modify, List.mem_cons]
    by_cases hk : k = i
    · subst hk
      simp only [h.1, ↓reduceIte, or_false]
    · simp only [Ne.symm hk, ↓reduceIte, hk, false_or]

/-- Modifying entries keeps the size. -/
theorem size_foldl_modify (f : ℕ → ℕ) :
    ∀ (ws : List ℕ) (c : Array ℕ), (ws.foldl (fun c i ↦ c.modify i f) c).size = c.size
  | [], _ => rfl
  | i :: ws, c => by rw [List.foldl_cons, size_foldl_modify f ws, Array.size_modify]

/-! ### Loops over ranges -/

/-- `foldRange` is a fold over `lo, …, hi - 1`. -/
theorem _root_.Clap.Opt.foldRange_eq {β : Type u} (lo hi : ℕ) (init : β) (f : β → ℕ → β) :
    Opt.foldRange lo hi init f = (List.range' lo (hi - lo)).foldl f init := by
  have key : ∀ n i acc, hi - i = n →
      Opt.foldRange.go hi f i acc = (List.range' i (hi - i)).foldl f acc := by
    intro n
    induction n with
    | zero =>
      intro i acc hn
      rw [Opt.foldRange.go, if_neg (by omega), hn]
      rfl
    | succ n ih =>
      intro i acc hn
      rw [Opt.foldRange.go, if_pos (by omega), ih (i + 1) _ (by omega), hn, List.range'_succ,
        List.foldl_cons, show hi - (i + 1) = n by omega]
  exact key _ lo init rfl

/-- A property of the index that every step of `foldRange lo hi` keeps holds at `max lo hi`. -/
theorem foldRange_induction_from {β : Type} (P : ℕ → β → Prop) {lo hi : ℕ} {init : β}
    {f : β → ℕ → β} (h0 : P lo init)
    (hs : ∀ k acc, lo ≤ k → k < hi → P k acc → P (k + 1) (f acc k)) :
    P (max lo hi) (Opt.foldRange lo hi init f) := by
  have key : ∀ d i acc, hi - i = d → lo ≤ i → P i acc →
      P (max i hi) (Opt.foldRange.go hi f i acc) := by
    intro d
    induction d with
    | zero =>
      intro i acc hd hli hp
      rw [Opt.foldRange.go, if_neg (by omega), show max i hi = i by omega]
      exact hp
    | succ d ih =>
      intro i acc hd hli hp
      rw [Opt.foldRange.go, if_pos (by omega)]
      have := ih (i + 1) (f acc i) (by omega) (by omega) (hs i acc hli (by omega) hp)
      rwa [show max (i + 1) hi = max i hi by omega] at this
  exact key _ lo init rfl le_rfl h0

/-- A property that every step of `foldRange` keeps holds at its end. -/
theorem foldRange_induction {β : Type} (P : ℕ → β → Prop) {n : ℕ} {init : β} {f : β → ℕ → β}
    (h0 : P 0 init) (hs : ∀ k acc, k < n → P k acc → P (k + 1) (f acc k)) :
    P n (Opt.foldRange 0 n init f) := by
  simpa only [Nat.zero_max] using foldRange_induction_from P h0 fun k acc _ hk ↦ hs k acc hk

/-- A property that every step of `foldRange lo hi` keeps holds at its end. -/
theorem foldRange_inv {β : Type} (Q : β → Prop) {lo hi : ℕ} {init : β} {f : β → ℕ → β}
    (h0 : Q init) (hs : ∀ k acc, k < hi → Q acc → Q (f acc k)) :
    Q (Opt.foldRange lo hi init f) :=
  foldRange_induction_from (fun _ ↦ Q) h0 fun k acc _ hk ↦ hs k acc hk

/-! ### The indices of the true entries -/

/-- `trueIndices U` lists the indices below `n` where `P` holds when `U` reads `P` below `n`. -/
theorem _root_.Clap.Opt.toList_trueIndices {n : ℕ} {P : ℕ → Bool} (U : Array Bool)
    (hU : ∀ k, U[k]? = if k < n then some (P k) else none) :
    (Opt.trueIndices U).toList = (List.range n).filter P := by
  have hs : U.size = n := by
    rcases Nat.lt_trichotomy U.size n with h | h | h
    · have := hU U.size
      rw [Array.getElem?_eq_none (le_refl _), if_pos h] at this
      cases this
    · exact h
    · have := hU n
      rw [Array.getElem?_eq_getElem h, if_neg (lt_irrefl n)] at this
      cases this
  have h := Opt.foldIdx_induction (as := U) (init := (#[] : Array ℕ))
    (f := fun out b i ↦ if b then out.push i else out)
    (fun i out ↦ out.toList = (List.range i).filter P) rfl fun i hi out hw ↦ by
      have hPi : U[i] = P i := by
        have := hU i
        rw [Array.getElem?_eq_getElem hi, if_pos (hs ▸ hi)] at this
        exact Option.some.inj this
      rw [List.range_succ, List.filter_append]
      by_cases hp : P i <;> simp only [hPi, hp, ↓reduceIte, Array.toList_push, hw,
        List.filter_cons_of_pos, List.filter_nil, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.append_nil]
  rw [Opt.trueIndices, h, hs]

/-- `trueIndices U` lists in order the indices of the true entries of `U`. -/
theorem _root_.Clap.Opt.toList_trueIndices_self (U : Array Bool) :
    (Opt.trueIndices U).toList = (List.range U.size).filter (U[·]?.getD false) :=
  Opt.toList_trueIndices U fun k ↦ by
    split_ifs with hk
    · rw [Array.getElem?_eq_getElem hk, Option.getD_some]
    · exact Array.getElem?_eq_none (Nat.le_of_not_lt hk)

/-- An index is in `trueIndices U` exactly when its entry is true. -/
theorem _root_.Clap.Opt.mem_trueIndices {U : Array Bool} {j : ℕ} :
    j ∈ Opt.trueIndices U ↔ U[j]? = some true := by
  rw [← Array.mem_toList_iff, Opt.toList_trueIndices_self, List.mem_filter, List.mem_range]
  by_cases hj : j < U.size
  · rw [Array.getElem?_eq_getElem hj, Option.getD_some, Option.some_inj]
    exact and_iff_right hj
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
    exact iff_of_false (fun h ↦ hj h.1) nofun

/-- `trueIndices U` has at most one index per entry of `U`. -/
theorem _root_.Clap.Opt.size_trueIndices_le {U : Array Bool} :
    (Opt.trueIndices U).size ≤ U.size := by
  rw [← Array.length_toList, Opt.toList_trueIndices_self]
  exact (List.length_filter_le ..).trans (List.length_range ..).le

/-! ### `Except`, `forIn` and `mapM` -/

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

/-- Binding a success runs the rest on its value. -/
theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- A `forIn'` loop whose body yields at every element returns its start value. -/
theorem forIn'_eq_pure {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w} {β : Type u}
    (b : β) : ∀ (l : List α) (f : (a : α) → a ∈ l → β → m (ForInStep β)),
      (∀ x hx, f x hx b = pure (.yield b)) → forIn' l b f = pure b
  | [], _, _ => rfl
  | x :: l, f, h => by
    rw [List.forIn'_cons, h x List.mem_cons_self, pure_bind]
    exact forIn'_eq_pure b l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- A loop whose body yields at every element returns its start value. -/
theorem forIn_eq_pure {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w} {β : Type u}
    (b : β) (f : α → β → m (ForInStep β)) :
    ∀ l : List α, (∀ x ∈ l, f x b = pure (.yield b)) → forIn l b f = pure b :=
  fun l h ↦ forIn'_eq_pure b l (fun a _ ↦ f a) h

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

/-- When `l.mapM f` is `some vs`, the elements of `vs` are the values `f` gives on `l`. -/
theorem mapM_eq_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (vs : List β), l.mapM f = some vs →
      (∀ y ∈ vs, ∃ x ∈ l, f x = some y) ∧ ∀ x ∈ l, ∃ y ∈ vs, f x = some y
  | [], vs, h => by
    rw [List.mapM_nil] at h
    obtain rfl := Option.some.inj h
    exact ⟨fun y hy ↦ absurd hy List.not_mem_nil, fun x hx ↦ absurd hx List.not_mem_nil⟩
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      cases h
    | some b =>
      cases hl : l.mapM f with
      | none =>
        rw [hfa, hl] at h
        cases h
      | some bs =>
        rw [hfa, hl] at h
        obtain rfl := Option.some.inj h
        obtain ⟨h1, h2⟩ := mapM_eq_some_mem f l bs hl
        refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, List.mem_cons_self, hfa⟩
          · obtain ⟨x, hx, hxy⟩ := h1 y hy
            exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨b, List.mem_cons_self, hfa⟩
          · obtain ⟨y, hy, hxy⟩ := h2 x hx
            exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-! ### Folds of `max` -/

/-- Folding `max m (key a + 1)` over `l` from `m` gives at least `m`. -/
theorem le_foldl_max_key {α : Type} (key : α → ℕ) (f : ℕ → α → ℕ)
    (hf : ∀ m a, f m a = max m (key a + 1)) : ∀ (m : ℕ) (l : List α), m ≤ l.foldl f m
  | _, [] => Nat.le_refl _
  | m, a :: l => by
    rw [List.foldl_cons]
    exact Nat.le_trans (by rw [hf]; exact Nat.le_max_left _ _) (le_foldl_max_key key f hf _ l)

/-- Folding `max m (key a + 1)` over `l` gives more than the key of each member of `l`. -/
theorem lt_foldl_max_key {α : Type} (key : α → ℕ) (f : ℕ → α → ℕ)
    (hf : ∀ m a, f m a = max m (key a + 1)) :
    ∀ (m : ℕ) (l : List α) (x : α), x ∈ l → key x < l.foldl f m
  | _, [], _, hx => absurd hx List.not_mem_nil
  | m, a :: l, x, hx => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · refine Nat.lt_of_lt_of_le ?_ (le_foldl_max_key key f hf _ l)
      rw [hf]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · exact lt_foldl_max_key key f hf _ l x hx

end Clap.SoundComplete
