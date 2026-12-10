import Clap.SoundComplete.Stages.ToCs

/-! What the rules of `cfold` mean for values, and the folded heap that keeps every value. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Values of nodes -/

/-- `f <$> a <*> b` is `some v` exactly when `a` and `b` hold values that `f` takes to `v`. -/
theorem seq_map_eq_some_iff {f : ZMod p → ZMod p → ZMod p} {a b : Option (ZMod p)} {v : ZMod p} :
    f <$> a <*> b = some v ↔ ∃ x y, a = some x ∧ b = some y ∧ f x y = v := by
  cases a <;> cases b <;>
    simp only [Option.map_eq_map, Option.map_none, Option.map_some, Option.seq_some, reduceCtorEq,
      Option.some.injEq, false_and, and_false, and_self, exists_const, iff_false, exists_and_left,
      ↓existsAndEq, true_and, exists_eq_left'] <;>
    intro h <;> cases h

/-- A constant node is worth its constant under every store. -/
theorem eval_of_getElem?_c {Γ : VarStore p} {σ : HashConsSt p} {r : ExprRef} {k : ZMod p}
    (h : σ.exprs[r]? = some (.c k)) : [Γ, σ|r] = some k := by
  rw [eval_eq_evalRec (e := ⦃r, σ⦄) (Array.getElem?_eq_some_iff.mp h).1]
  exact evalRec_c h

/-- The value of a ref is `k` when its node is the constant `k`. -/
theorem eq_of_getElem?_c {Γ : VarStore p} {σ : HashConsSt p} {r : ExprRef} {a : ZMod p}
    (h : [Γ, σ|r] = some a) : ∀ k, σ.exprs[r]? = some (.c k) → a = k :=
  fun _ hk ↦ Option.some.inj (h.symm.trans (eval_of_getElem?_c hk))

/-- A binary node with a value is worth `apply op` of its operands' values. -/
theorem eval_binary_eq_some [Fact p.Prime] {Γ : VarStore p} {σ : HashConsSt p} {i l r : ExprRef}
    {op : BinaryOp} {x : ZMod p} (hi : i < σ.size) (hd : σ.exprs[i]? = some (.binary_op l r op))
    (hl : l < σ.size) (hr : r < σ.size) (h : [Γ, σ|i] = some x) :
    ∃ a b, [Γ, σ|l] = some a ∧ [Γ, σ|r] = some b ∧ Opt.Cfold.apply op a b = x := by
  rw [eval_binary (σ := σ) (va := [Γ, σ|l]) (vb := [Γ, σ|r]) ⟨hl, rfl⟩ ⟨hr, rfl⟩
    (MonotonicExt.refl σ) hi hd, seq_map_eq_some_iff] at h
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨a, b, ha, hb, by cases op <;> rfl⟩

/-! ### The rules -/

/-- Rule `.const k` means `apply op x y = k` when `x` and `y` agree with their constant nodes. -/
theorem _root_.Clap.Opt.Cfold.apply_of_rule_eq_const [Fact p.Prime] {op : BinaryOp}
    {a b : Option (CacheExpr p)} {x y k : ZMod p} (ha : ∀ k, a = some (.c k) → x = k)
    (hb : ∀ k, b = some (.c k) → y = k) (h : Opt.Cfold.rule op a b = .const k) :
    Opt.Cfold.apply op x y = k := by
  unfold Opt.Cfold.rule at h
  split at h <;> (try split_ifs at h) <;>
    simp_all only [Option.some.injEq, CacheExpr.c.injEq, forall_eq', imp_false, reduceCtorEq,
      Opt.Cfold.apply, Opt.Cfold.Rule.const.injEq]

/-- Rule `.left` means `apply op x y = x` when `x` and `y` agree with their constant nodes. -/
theorem _root_.Clap.Opt.Cfold.apply_of_rule_eq_left [Fact p.Prime] {op : BinaryOp}
    {a b : Option (CacheExpr p)} {x y : ZMod p} (ha : ∀ k, a = some (.c k) → x = k)
    (hb : ∀ k, b = some (.c k) → y = k) (h : Opt.Cfold.rule op a b = .left) :
    Opt.Cfold.apply op x y = x := by
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  unfold Opt.Cfold.rule at h
  split at h <;> (try split_ifs at h) <;>
    simp_all only [Option.some.injEq, CacheExpr.c.injEq, forall_eq', imp_false, reduceCtorEq,
      beq_iff_eq, ZMod.val_eq_zero, ZMod.val_eq_one h1, Opt.Cfold.apply, zero_mul, add_zero,
      sub_zero, mul_one]

/-- Rule `.right` means `apply op x y = y` when `x` and `y` agree with their constant nodes. -/
theorem _root_.Clap.Opt.Cfold.apply_of_rule_eq_right [Fact p.Prime] {op : BinaryOp}
    {a b : Option (CacheExpr p)} {x y : ZMod p} (ha : ∀ k, a = some (.c k) → x = k)
    (hb : ∀ k, b = some (.c k) → y = k) (h : Opt.Cfold.rule op a b = .right) :
    Opt.Cfold.apply op x y = y := by
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  unfold Opt.Cfold.rule at h
  split at h <;> (try split_ifs at h) <;>
    simp_all only [Option.some.injEq, CacheExpr.c.injEq, forall_eq', imp_false, reduceCtorEq,
      beq_iff_eq, ZMod.val_eq_zero, ZMod.val_eq_one h1, Opt.Cfold.apply, zero_add, one_mul,
      mul_zero]

/-! ### The folded heap -/

/-- Saving `l ⋆ r` extends the heap and gives a ref worth `apply op` of their values. -/
theorem spec_saveExpr_binary [Fact p.Prime] {heap : HashConsSt p} {l r : ExprRef}
    {op : BinaryOp} (hl : l < heap.size) (hr : r < heap.size) :
    MonotonicSpec (HashConsM.saveExpr (.binary_op l r op)) heap fun heap' ref ↦
      ref < heap'.size ∧ ∀ (Γ : VarStore p) a b, [Γ, heap|l] = some a → [Γ, heap|r] = some b →
        [Γ, heap'|ref] = some (Opt.Cfold.apply op a b) := by
  cases op
  · exact ⟨HashConsM.isPrefixOf_of_wellFormed HashConsM.wellFormed_mkAdd,
      HashConsM.getResult_lt_getHashConsState_size_mkAdd hl hr, fun Γ a b ha hb ↦
        (spec_mkAdd (Γ := Γ) (va := some a) (vb := some b) ⟨hl, ha⟩ ⟨hr, hb⟩).2.2⟩
  · exact ⟨HashConsM.isPrefixOf_of_wellFormed HashConsM.wellFormed_mkSub,
      HashConsM.getResult_lt_getHashConsState_size_mkSub hl hr, fun Γ a b ha hb ↦
        (spec_mkSub (Γ := Γ) (va := some a) (vb := some b) ⟨hl, ha⟩ ⟨hr, hb⟩).2.2⟩
  · exact ⟨HashConsM.isPrefixOf_of_wellFormed HashConsM.wellFormed_mkMul,
      HashConsM.getResult_lt_getHashConsState_size_mkMul hl hr, fun Γ a b ha hb ↦
        (spec_mkMul (Γ := Γ) (va := some a) (vb := some b) ⟨hl, ha⟩ ⟨hr, hb⟩).2.2⟩

/-- The invariant of `foldHeap` once it has folded the first `refs.size` nodes of `σ`. -/
structure _root_.Clap.Opt.Cfold.Inv (σ : HashConsSt p) (refs : Array ExprRef)
    (heap : HashConsSt p) : Prop where
  /-- The heap extends `σ`. -/
  ext : MonotonicExt σ heap
  /-- Each folded ref is a ref of the heap. -/
  lt : ∀ j (h : j < refs.size), refs[j] < heap.size
  /-- Each folded ref has every value its node has. -/
  value : ∀ (Γ : VarStore p) j (h : j < refs.size) x, [Γ, σ|j] = some x →
    [Γ, heap|refs[j]] = some x

/-- In an extended heap, pushing a ref with every value of the next node keeps the invariant. -/
theorem _root_.Clap.Opt.Cfold.Inv.push {σ heap heap' : HashConsSt p} {refs : Array ExprRef}
    {ref : ExprRef} (h : Opt.Cfold.Inv σ refs heap) (hx : MonotonicExt heap heap')
    (href : ref < heap'.size)
    (hval : ∀ (Γ : VarStore p) x, [Γ, σ|refs.size] = some x → [Γ, heap'|ref] = some x) :
    Opt.Cfold.Inv σ (refs.push ref) heap' := by
  refine ⟨h.ext.trans hx, fun j hj ↦ ?_, fun Γ j hj x hv ↦ ?_⟩
  · rw [Array.getElem_push]
    split
    · exact hx.lt_size (h.lt j _)
    · exact href
  · rw [Array.getElem_push]
    split
    · next hj' =>
      rw [eval_eq_some_of_wellFormed_of_isPrefixOf (h.lt j hj') hx]
      exact h.value Γ j hj' x hv
    · next hj' =>
      obtain rfl : j = refs.size := by
        simp only [Array.size_push, Order.lt_add_one_iff] at hj
        omega
      exact hval Γ x hv

/-- `foldHeap` gives one folded ref per node of `σ` and keeps the invariant. -/
theorem _root_.Clap.Opt.Cfold.foldHeap_spec [Fact p.Prime] (σ : HashConsSt p) :
    (Opt.Cfold.foldHeap σ).1.size = σ.exprs.size ∧
      Opt.Cfold.Inv σ (Opt.Cfold.foldHeap σ).1 (Opt.Cfold.foldHeap σ).2.1 := by
  unfold Opt.Cfold.foldHeap
  refine Opt.foldIdx_induction (fun i (acc : Array ExprRef × HashConsSt p × Array ExprRef) ↦
    acc.1.size = i ∧ Opt.Cfold.Inv σ acc.1 acc.2.1) ?_ ?_
  · exact ⟨rfl, MonotonicExt.refl σ, fun j hj ↦ absurd hj (Nat.not_lt_zero j),
      fun _ j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  · intro i hi acc ⟨hsize, h⟩
    obtain ⟨refs, heap, origins⟩ := acc
    dsimp only at hsize h ⊢
    subst hsize
    split
    · next l r op he =>
      have hwf := σ.wellFormed refs.size hi
      rw [Array.getElem?_eq_getElem hi, he] at hwf
      simp only [Option.any_some, decide_eq_true_eq, CacheExpr.wellFormed] at hwf
      obtain ⟨hl, hr⟩ := hwf
      have hd : σ.exprs[refs.size]? = some (.binary_op l r op) := by
        rw [Array.getElem?_eq_getElem hi, he]
      have hops : ∀ (Γ : VarStore p) x, [Γ, σ|refs.size] = some x → ∃ a b,
          [Γ, heap|refs[l]] = some a ∧ [Γ, heap|refs[r]] = some b ∧ Opt.Cfold.apply op a b = x := by
        intro Γ x hx
        obtain ⟨a, b, ha, hb, rfl⟩ :=
          eval_binary_eq_some hi hd (Nat.lt_trans hl hi) (Nat.lt_trans hr hi) hx
        exact ⟨a, b, h.value Γ l hl a ha, h.value Γ r hr b hb, rfl⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl, Option.getD_some,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
      rcases hrule : Opt.Cfold.rule op heap.exprs[refs[l]]? heap.exprs[refs[r]]? with
        k | _ | _ | _
      · dsimp only
        rcases hm : (HashConsM.mkConstant k).run heap with ⟨ref, heap'⟩
        dsimp only
        have hx : MonotonicExt heap heap' := by
          have := HashConsM.isPrefixOf_of_wellFormed (σ := heap)
            (HashConsM.wellFormed_mkConstant (c := k))
          rw [HashConsM.getHashConsState, hm] at this
          exact this
        have href : ref < heap'.size := by
          have := HashConsM.getResult_lt_getHashConsState_size_mkConstant (σ := heap) (c := k)
          rw [HashConsM.getResult, HashConsM.getHashConsState, hm] at this
          exact this
        refine ⟨Array.size_push .., h.push hx href fun Γ x hv ↦ ?_⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := hops Γ x hv
        have hk := (spec_mkConstant Γ k heap).2.2
        rw [hm] at hk
        rw [hk, Opt.Cfold.apply_of_rule_eq_const (eq_of_getElem?_c ha) (eq_of_getElem?_c hb) hrule]
      · dsimp only
        refine ⟨Array.size_push .., h.push (MonotonicExt.refl heap) (h.lt l hl) fun Γ x hv ↦ ?_⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := hops Γ x hv
        rw [ha, Opt.Cfold.apply_of_rule_eq_left (eq_of_getElem?_c ha) (eq_of_getElem?_c hb) hrule]
      · dsimp only
        refine ⟨Array.size_push .., h.push (MonotonicExt.refl heap) (h.lt r hr) fun Γ x hv ↦ ?_⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := hops Γ x hv
        rw [hb, Opt.Cfold.apply_of_rule_eq_right (eq_of_getElem?_c ha) (eq_of_getElem?_c hb) hrule]
      · dsimp only
        split
        · dsimp only
          refine ⟨Array.size_push .., h.push (MonotonicExt.refl heap) (h.ext.lt_size hi)
            fun Γ x hv ↦ ?_⟩
          rw [eval_eq_some_of_wellFormed_of_isPrefixOf (result := refs.size) hi h.ext]
          exact hv
        · have hs := spec_saveExpr_binary (op := op) (h.lt l hl) (h.lt r hr)
          rcases hm : (HashConsM.saveExpr (.binary_op refs[l] refs[r] op)).run heap with
            ⟨ref, heap'⟩
          rw [MonotonicSpec, hm] at hs
          dsimp only at hs ⊢
          refine ⟨Array.size_push .., h.push hs.1 hs.2.1 fun Γ x hv ↦ ?_⟩
          obtain ⟨a, b, ha, hb, rfl⟩ := hops Γ x hv
          exact hs.2.2 Γ a b ha hb
    · dsimp only
      refine ⟨Array.size_push .., h.push (MonotonicExt.refl heap) (h.ext.lt_size hi)
        fun Γ x hv ↦ ?_⟩
      rw [eval_eq_some_of_wellFormed_of_isPrefixOf (result := refs.size) hi h.ext]
      exact hv

/-! ### The pass -/

/-- `b` is in `mapLoop as f` exactly when it is `f a` for some `a` in `as`. -/
theorem _root_.Clap.Opt.mem_mapLoop {α β : Type} {as : Array α} {f : α → β} {b : β} :
    b ∈ Opt.mapLoop as f ↔ ∃ a ∈ as, f a = b := by
  have h := Opt.foldIdx_induction (as := as) (init := (.emptyWithCapacity as.size : Array β))
    (f := fun out a _ ↦ out.push (f a)) (fun i out ↦ out.toList = (as.toList.take i).map f)
    (by simp only [Array.emptyWithCapacity_eq, Array.toList_empty, List.take_zero, List.map_nil])
    fun i hi out hout ↦ by
      simp only [Array.toList_push, hout, List.map_take, List.take_add_one, Array.length_toList,
        hi, getElem?_pos, Array.getElem_toList, Option.toList_some, List.map_append, List.map_cons,
        List.map_nil]
  rw [Opt.mapLoop, ← Array.mem_toList_iff, h,
    List.take_of_length_le (by simp only [Array.length_toList, Std.le_refl]), List.mem_map]
  simp only [Array.mem_toList_iff]

/-- When the assertions read slots of `T`, `run` keeps the system's satisfaction on `T`. -/
theorem _root_.Clap.Opt.Cfold.run_sat [Fact p.Prime] {cs : ConstraintSystem p}
    {T : Array (ZMod p)} (h : cs.VarsBelow T.size) : (Opt.Cfold.run cs).1.Sat T ↔ cs.Sat T := by
  unfold Opt.Cfold.run
  dsimp only
  split_ifs
  · obtain ⟨hsize, hinv⟩ := Opt.Cfold.foldHeap_spec cs.σ
    rcases hf : Opt.Cfold.foldHeap cs.σ with ⟨refs, heap, origins⟩
    rw [hf] at hsize hinv
    dsimp only at hsize hinv ⊢
    unfold ConstraintSystem.Sat
    have key : ∀ e ∈ cs.eq0s,
        [traceStore T, heap|refs[e]?.getD 0] = [traceStore T, cs.σ|e] := by
      intro e he
      obtain ⟨hlt, hvars⟩ := h e he
      have hsome : ([traceStore T, cs.σ|e]).isSome := by
        rw [eval_isSome_iff hlt]
        intro v hv
        exact mem_traceStore_iff.mpr (hvars hv)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have he' : e < refs.size := by rw [hsize]; exact hlt
      rw [Array.getElem?_eq_getElem he', Option.getD_some, hx]
      exact hinv.value _ e he' x hx
    constructor
    · intro hs e he
      rw [← key e he]
      exact hs _ (Opt.mem_mapLoop.mpr ⟨e, he, rfl⟩)
    · intro hs e' he'
      obtain ⟨e, he, rfl⟩ := Opt.mem_mapLoop.mp he'
      rw [key e he]
      exact hs e he
  · exact Iff.rfl

end Clap.SoundComplete
