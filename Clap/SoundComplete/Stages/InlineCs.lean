import Clap.SoundComplete.Stages.ToCs
import Clap.SoundComplete.Stages.CfoldLemmas
import Clap.SoundComplete.Stages.Poly4
import Clap.Compiler.Opt.InlineCs

/-! Pre-lowering `inline` soundness and completeness on constraint systems. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Prefix induction -/

/-- Equivalence under strict prefix assumptions implies global equivalence. -/
theorem forall_iff_of_prefix {n : ℕ} {P P' : ℕ → Prop}
    (h : ∀ a < n, (∀ j < a, P j) → (P' a ↔ P a)) :
    (∀ a < n, P' a) ↔ (∀ a < n, P a) := by
  constructor
  · intro h' a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      exact (h a ha fun j hj ↦ ih j hj (Nat.lt_trans hj ha)).mp (h' a ha)
  · intro hp a ha
    exact (h a ha fun j hj ↦ hp j (Nat.lt_trans hj ha)).mpr (hp a ha)

/-! ### Variable bounds for `Poly4` and `HashConsSt` -/

/-- Every wire appearing in `f` is positive with its slot in `S`. -/
def PolyVarsIn (S : Set ℕ) (f : Opt.Poly4 p) : Prop :=
  ∀ t ∈ f, ∀ w ∈ t.1, 0 < w ∧ w - 1 ∈ S

/-- Every monomial in `sumSorted a` comes from a monomial of `a`. -/
theorem fst_mem_of_mem_sumSorted [Fact p.Prime] {κ : Type} [BEq κ] [LawfulBEq κ]
    {a : List (κ × ZMod p)} {t : κ × ZMod p} (ht : t ∈ Opt.sumSorted a) :
    ∃ s ∈ a, s.1 = t.1 := by
  unfold Opt.sumSorted at ht
  dsimp only at ht
  have ht' := (List.mem_filter.mp (List.mem_reverse.mp ht)).1
  have hfold : ∀ (l acc : List (κ × ZMod p)),
      (∀ x ∈ acc, ∃ s ∈ a, s.1 = x.1) →
      (∀ x ∈ l, ∃ s ∈ a, s.1 = x.1) →
      ∀ x ∈ l.foldl (fun acc (i, c) ↦
        match acc with
        | (j, d) :: rest => if i == j then (j, d + c) :: rest else (i, c) :: acc
        | [] => [(i, c)]) acc, ∃ s ∈ a, s.1 = x.1 := by
    intro l
    induction l with
    | nil => intro acc hacc _ x hx; exact hacc x hx
    | cons hd tl ih =>
      intro acc hacc hl
      rw [List.foldl_cons]
      refine ih _ (fun x hx ↦ ?_) (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      dsimp only at hx
      cases acc with
      | nil =>
        rw [List.mem_singleton] at hx
        subst hx
        exact hl hd List.mem_cons_self
      | cons y rest =>
        dsimp only at hx
        split at hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hacc y List.mem_cons_self
          · exact hacc x (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hl hd List.mem_cons_self
          · exact hacc x hx
  exact hfold a [] (fun _ h ↦ absurd h List.not_mem_nil) (fun x hx ↦ ⟨x, hx, rfl⟩) t ht'

/-- Canonicalizing a `Poly4` preserves `PolyVarsIn`. -/
theorem polyVarsIn_canonical [Fact p.Prime] {S : Set ℕ} {f : Opt.Poly4 p}
    (hf : PolyVarsIn S f) : PolyVarsIn S (Opt.Poly4.canonical f) := by
  unfold Opt.Poly4.canonical
  split
  · exact hf
  · intro t ht w hw
    obtain ⟨s, hs, hst⟩ := fst_mem_of_mem_sumSorted ht
    have hs' : s ∈ f := (List.mergeSort_perm _ _).mem_iff.mp hs
    exact hf s hs' w (hst ▸ hw)

/-- `Poly4.const` satisfies `PolyVarsIn`. -/
theorem polyVarsIn_const [Fact p.Prime] {S : Set ℕ} (k : ZMod p) :
    PolyVarsIn S (Opt.Poly4.const k) := by
  unfold Opt.Poly4.const
  split
  · intro t ht; cases ht
  · intro t ht w hw
    rw [List.mem_singleton] at ht
    subst ht
    cases hw

/-- `Poly4.var (s + 1)` satisfies `PolyVarsIn` when `s ∈ S`. -/
theorem polyVarsIn_var_succ [Fact p.Prime] {S : Set ℕ} {s : ℕ} (hs : s ∈ S) :
    PolyVarsIn S (Opt.Poly4.var (p := p) (s + 1)) := by
  intro t ht w hw
  simp only [Opt.Poly4.var, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
    List.mem_singleton] at ht
  subst ht
  rw [List.mem_singleton] at hw
  subst hw
  exact ⟨Nat.succ_pos s, hs⟩

/-- `Poly4.add` preserves `PolyVarsIn`. -/
theorem polyVarsIn_add [Fact p.Prime] {S : Set ℕ} {f g : Opt.Poly4 p}
    (hf : PolyVarsIn S f) (hg : PolyVarsIn S g) : PolyVarsIn S (Opt.Poly4.add f g) := by
  intro t ht w hw
  obtain ⟨s, hs, hst⟩ := fst_mem_of_mem_sumSorted ht
  have hs' := (List.merge_perm_append _).mem_iff.mp hs
  rcases List.mem_append.mp hs' with hsf | hsg
  · exact hf s hsf w (hst ▸ hw)
  · exact hg s hsg w (hst ▸ hw)

/-- `Poly4.sub` preserves `PolyVarsIn`. -/
theorem polyVarsIn_sub [Fact p.Prime] {S : Set ℕ} {f g : Opt.Poly4 p}
    (hf : PolyVarsIn S f) (hg : PolyVarsIn S g) : PolyVarsIn S (Opt.Poly4.sub f g) := by
  unfold Opt.Poly4.sub
  dsimp only
  refine polyVarsIn_add hf fun t ht w hw ↦ ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hg s hs w hw

/-- `Poly4.scale` preserves `PolyVarsIn`. -/
theorem polyVarsIn_scale [Fact p.Prime] {S : Set ℕ} (k : ZMod p) {f : Opt.Poly4 p}
    (hf : PolyVarsIn S f) : PolyVarsIn S (Opt.Poly4.scale k f) := by
  unfold Opt.Poly4.scale
  split
  · intro t ht; cases ht
  · intro t ht w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hf s hs w hw

/-- `Poly4.mulRaw` preserves `PolyVarsIn`. -/
theorem polyVarsIn_mulRaw [Fact p.Prime] {S : Set ℕ} {f g : Opt.Poly4 p}
    (hf : PolyVarsIn S f) (hg : PolyVarsIn S g) : PolyVarsIn S (Opt.Poly4.mulRaw f g) := by
  unfold Opt.Poly4.mulRaw
  dsimp only
  refine polyVarsIn_canonical fun t ht w hw ↦ ?_
  obtain ⟨s₁, hs₁, ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp ht'
  have hw' := (List.merge_perm_append _).mem_iff.mp hw
  rcases List.mem_append.mp hw' with hw₁ | hw₂
  · exact hf s₁ hs₁ w hw₁
  · exact hg s₂ hs₂ w hw₂

/-- `Poly4.mul?` preserves `PolyVarsIn`. -/
theorem polyVarsIn_mul? [Fact p.Prime] {S : Set ℕ} {f g h : Opt.Poly4 p}
    (hf : PolyVarsIn S f) (hg : PolyVarsIn S g) (hm : Opt.Poly4.mul? f g = some h) :
    PolyVarsIn S h := by
  unfold Opt.Poly4.mul? at hm
  split at hm
  · obtain rfl := Option.some.inj hm
    intro t ht; cases ht
  · split at hm
    · cases hm
    · dsimp only at hm
      split at hm
      · obtain rfl := Option.some.inj hm
        exact polyVarsIn_mulRaw hf hg
      · cases hm

/-- `reduceMonom` keeps only wires already in the monomial. -/
theorem mem_of_mem_reduceMonom (isBool : ℕ → Bool) :
    ∀ {m : Opt.Monom} {w : ℕ}, w ∈ Opt.Poly4.reduceMonom isBool m → w ∈ m
  | [], _, h => by simp [Opt.Poly4.reduceMonom] at h
  | [_], _, h => by simp [Opt.Poly4.reduceMonom] at h; exact List.mem_singleton.mpr h
  | b₁ :: b₂ :: rest, w, h => by
    unfold Opt.Poly4.reduceMonom at h
    split at h
    · have hw := mem_of_mem_reduceMonom isBool h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    · rcases List.mem_cons.mp h with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_reduceMonom isBool hw)

/-- `Poly4.reduceBool` preserves `PolyVarsIn`. -/
theorem polyVarsIn_reduceBool [Fact p.Prime] {S : Set ℕ} (isBool : ℕ → Bool) {f : Opt.Poly4 p}
    (hf : PolyVarsIn S f) : PolyVarsIn S (Opt.Poly4.reduceBool isBool f) := by
  unfold Opt.Poly4.reduceBool
  refine polyVarsIn_canonical fun t ht w hw ↦ ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hf s hs w (mem_of_mem_reduceMonom isBool hw)

/-- Every wire in `Poly4.vars f` appears in some monomial of `f`. -/
theorem exists_mem_of_mem_vars [Fact p.Prime] {f : Opt.Poly4 p} {w : ℕ}
    (hw : w ∈ Opt.Poly4.vars f) : ∃ t ∈ f, w ∈ t.1 := by
  unfold Opt.Poly4.vars at hw
  dsimp only at hw
  have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l.foldr (fun v acc ↦
      match acc with
      | u :: _ => if u == v then acc else v :: acc
      | [] => [v]) [] → x ∈ l := by
    intro l
    induction l with
    | nil => intro x hx; cases hx
    | cons a rest ih =>
      intro x hx
      rw [List.foldr_cons] at hx
      cases hacc : rest.foldr _ [] with
      | nil =>
        rw [hacc] at hx
        rw [List.mem_singleton] at hx
        subst hx
        exact List.mem_cons_self
      | cons u us =>
        rw [hacc] at hx
        dsimp only at hx
        split at hx
        · exact List.mem_cons_of_mem _ (ih x (hacc ▸ hx))
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih x (hacc ▸ hx))
  have hw' := (List.mergeSort_perm _ _).mem_iff.mp (hfold _ w hw)
  exact List.mem_flatMap.mp hw'

/-- If `PolyVarsIn S f` holds then every wire in `Poly4.vars f` is positive with slot in `S`. -/
theorem polyVarsIn_mem_vars [Fact p.Prime] {S : Set ℕ} {f : Opt.Poly4 p} (hf : PolyVarsIn S f)
    {w : ℕ} (hw : w ∈ Opt.Poly4.vars f) : 0 < w ∧ w - 1 ∈ S := by
  obtain ⟨t, ht, hwt⟩ := exists_mem_of_mem_vars hw
  exact hf t ht w hwt

/-! ### `HashConsSt` variable and evaluation helpers -/

/-- A binary node in `VarsIn` has both children in `VarsIn`. -/
theorem varsIn_binary_children {σ : HashConsSt p} {r l r' : ExprRef} {op : BinaryOp} {S : Set ℕ}
    (hr : VarsIn σ r S) (hd : σ.exprs[r]? = some (.binary_op l r' op)) :
    VarsIn σ l S ∧ VarsIn σ r' S := by
  have hwf := σ.wellFormed r hr.1
  rw [hd] at hwf
  simp only [Option.any_some, decide_eq_true_eq, CacheExpr.wellFormed] at hwf
  have hl : l < σ.size := Nat.lt_trans hwf.1 hr.1
  have hr' : r' < σ.size := Nat.lt_trans hwf.2 hr.1
  have hvs : ⦃r, σ⦄.varSet = ⦃l, σ⦄.varSet ∪ ⦃r', σ⦄.varSet := by
    rw [Expr.varSet.eq_def]
    split <;> simp_all [Expr.deref]
  refine ⟨⟨hl, ?_⟩, ⟨hr', ?_⟩⟩
  · intro v hv
    exact hr.2 (hvs ▸ Set.mem_union_left _ hv)
  · intro v hv
    exact hr.2 (hvs ▸ Set.mem_union_right _ hv)

/-- A variable node in `VarsIn` has its slot in `S`. -/
theorem mem_of_varsIn_var {σ : HashConsSt p} {r s : ℕ} {S : Set ℕ}
    (hr : VarsIn σ r S) (hd : σ.exprs[r]? = some (.v s)) : s ∈ S := by
  have hvs : ⦃r, σ⦄.varSet = {s} := by
    rw [Expr.varSet.eq_def]
    split <;> simp_all [Expr.deref]
  exact hr.2 (hvs ▸ Set.mem_singleton s)

/-- Evaluating a variable node under `traceStore T` reads `fullWires T (s + 1)`. -/
theorem eval_of_getElem?_v [Fact p.Prime] {T : Array (ZMod p)} {σ : HashConsSt p} {r s : ℕ}
    (hd : σ.exprs[r]? = some (.v s)) (hs : s < T.size) :
    [traceStore T, σ | r] = some (fullWires T (s + 1)) := by
  have hr : r < σ.size := (Array.getElem?_eq_some_iff.mp hd).1
  rw [eval_eq_evalRec (e := ⦃r, σ⦄) hr]
  unfold Expr.evalRec
  split
  · simp_all [Expr.deref]
  · rename_i expr heq
    rw [Expr.deref, hd, Option.some.injEq] at heq
    subst heq
    simp [getElem?_traceStore, hs, fullWires]

/-- Saving a binary node always extends the heap monotonically. -/
theorem saveExpr_binary_mono {heap : HashConsSt p} (l r : ExprRef) (op : BinaryOp) :
    MonotonicExt heap ((HashConsM.saveExpr (.binary_op l r op)).run heap).2 := by
  cases op
  · exact HashConsM.isPrefixOf_of_wellFormed HashConsM.wellFormed_mkAdd
  · exact HashConsM.isPrefixOf_of_wellFormed HashConsM.wellFormed_mkSub
  · exact HashConsM.isPrefixOf_of_wellFormed HashConsM.wellFormed_mkMul

/-- Saving a binary node preserves `VarsIn` and evaluates to `Cfold.apply`. -/
theorem spec_saveExpr_binary_vars [Fact p.Prime] {heap : HashConsSt p} {l r : ExprRef}
    {op : BinaryOp} {S : Set ℕ} (hl : VarsIn heap l S) (hr : VarsIn heap r S) :
    MonotonicSpec (HashConsM.saveExpr (.binary_op l r op)) heap fun heap' ref ↦
      VarsIn heap' ref S ∧ ∀ (Γ : VarStore p) a b, [Γ, heap | l] = some a →
        [Γ, heap | r] = some b → [Γ, heap' | ref] = some (Opt.Cfold.apply op a b) := by
  cases op
  · have hv := spec_mkAdd_vars hl hr
    exact ⟨hv.1, hv.2, fun Γ a b ha hb ↦
      (spec_mkAdd (Γ := Γ) (va := some a) (vb := some b) ⟨hl.1, ha⟩ ⟨hr.1, hb⟩).2.2⟩
  · have hv := spec_mkSub_vars hl hr
    exact ⟨hv.1, hv.2, fun Γ a b ha hb ↦
      (spec_mkSub (Γ := Γ) (va := some a) (vb := some b) ⟨hl.1, ha⟩ ⟨hr.1, hb⟩).2.2⟩
  · have hv := spec_mkMul_vars hl hr
    exact ⟨hv.1, hv.2, fun Γ a b ha hb ↦
      (spec_mkMul (Γ := Γ) (va := some a) (vb := some b) ⟨hl.1, ha⟩ ⟨hr.1, hb⟩).2.2⟩

/-- Combined `VarsIn` and value spec for `mkConstant`. -/
private theorem spec_mkConstant_both (Γ : VarStore p) (S : Set ℕ) (c : ZMod p)
    (heap : HashConsSt p) :
    MonotonicSpec (HashConsM.mkConstant c) heap fun heap' ref ↦
      VarsIn heap' ref S ∧ [Γ, heap' | ref] = some c :=
  ⟨(spec_mkConstant_vars (S := S) c heap).1,
    (spec_mkConstant_vars (S := S) c heap).2,
    (spec_mkConstant Γ c heap).2.2⟩

/-- Combined `VarsIn` and value spec for `mkVar`. -/
private theorem spec_mkVar_both {T : Array (ZMod p)} {s : ℕ} (hs : s < T.size)
    (heap : HashConsSt p) :
    MonotonicSpec (HashConsM.mkVar s) heap fun heap' ref ↦
      VarsIn heap' ref (Set.Iio T.size) ∧ [traceStore T, heap' | ref] = some (fullWires T (s + 1)) := by
  refine ⟨(spec_mkVar_vars (S := Set.Iio T.size) hs heap).1,
    (spec_mkVar_vars (S := Set.Iio T.size) hs heap).2, ?_⟩
  have hv := (spec_mkVar (traceStore T) s heap).2.2
  rw [getElem?_traceStore, Array.getElem?_eq_getElem hs] at hv
  simpa [fullWires, hs] using hv

/-- Combined `VarsIn` and value spec for `mkAdd`. -/
private theorem spec_mkAdd_both {Γ : VarStore p} {S : Set ℕ} {heap : HashConsSt p}
    {a b : ExprRef} {va vb : ZMod p}
    (haV : VarsIn heap a S) (haE : [Γ, heap | a] = some va)
    (hbV : VarsIn heap b S) (hbE : [Γ, heap | b] = some vb) :
    MonotonicSpec (HashConsM.mkAdd a b) heap fun heap' ref ↦
      VarsIn heap' ref S ∧ [Γ, heap' | ref] = some (va + vb) :=
  ⟨(spec_mkAdd_vars haV hbV).1, (spec_mkAdd_vars haV hbV).2,
    (spec_mkAdd (Γ := Γ) (va := some va) (vb := some vb) ⟨haV.1, haE⟩ ⟨hbV.1, hbE⟩).2.2⟩

/-- Combined `VarsIn` and value spec for `mkSub`. -/
private theorem spec_mkSub_both {Γ : VarStore p} {S : Set ℕ} {heap : HashConsSt p}
    {a b : ExprRef} {va vb : ZMod p}
    (haV : VarsIn heap a S) (haE : [Γ, heap | a] = some va)
    (hbV : VarsIn heap b S) (hbE : [Γ, heap | b] = some vb) :
    MonotonicSpec (HashConsM.mkSub a b) heap fun heap' ref ↦
      VarsIn heap' ref S ∧ [Γ, heap' | ref] = some (va - vb) :=
  ⟨(spec_mkSub_vars haV hbV).1, (spec_mkSub_vars haV hbV).2,
    (spec_mkSub (Γ := Γ) (va := some va) (vb := some vb) ⟨haV.1, haE⟩ ⟨hbV.1, hbE⟩).2.2⟩

/-- Combined `VarsIn` and value spec for `mkMul`. -/
private theorem spec_mkMul_both {Γ : VarStore p} {S : Set ℕ} {heap : HashConsSt p}
    {a b : ExprRef} {va vb : ZMod p}
    (haV : VarsIn heap a S) (haE : [Γ, heap | a] = some va)
    (hbV : VarsIn heap b S) (hbE : [Γ, heap | b] = some vb) :
    MonotonicSpec (HashConsM.mkMul a b) heap fun heap' ref ↦
      VarsIn heap' ref S ∧ [Γ, heap' | ref] = some (va * vb) :=
  ⟨(spec_mkMul_vars haV hbV).1, (spec_mkMul_vars haV hbV).2,
    (spec_mkMul (Γ := Γ) (va := some va) (vb := some vb) ⟨haV.1, haE⟩ ⟨hbV.1, hbE⟩).2.2⟩

/-! ### Materialization specs -/

/-- Materializing a linear term always extends the heap monotonically. -/
theorem materializeTerm_mono [Fact p.Prime] (t : ℕ × ZMod p) (heap : HashConsSt p) :
    MonotonicSpec (Opt.Inline.materializeTerm t) heap fun _ _ ↦ True := by
  obtain ⟨i, c⟩ := t
  unfold Opt.Inline.materializeTerm
  dsimp only
  split
  · exact MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkConstant
  · split
    · exact MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkVar
    · refine MonotonicSpec.bind (MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkConstant)
        fun _ _ _ _ ↦ ?_
      refine MonotonicSpec.bind (MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkVar)
        fun _ _ _ _ ↦ ?_
      exact MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkMul

/-- Accumulating linear terms always extends the heap monotonically. -/
theorem materializeCoeffsAux_mono [Fact p.Prime] :
    ∀ (a : Coefficients p) (acc : ExprRef) (heap : HashConsSt p),
      MonotonicSpec (Opt.Inline.materializeCoeffsAux acc a) heap fun _ _ ↦ True
  | [], _, _ => MonotonicSpec.pure trivial
  | t :: rest, acc, heap => by
    unfold Opt.Inline.materializeCoeffsAux
    refine MonotonicSpec.bind (materializeTerm_mono t heap) fun heap₁ _ _ _ ↦ ?_
    refine MonotonicSpec.bind (MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkAdd)
      fun heap₂ sum _ _ ↦ ?_
    exact materializeCoeffsAux_mono rest sum heap₂

/-- Materializing a linear form always extends the heap monotonically. -/
theorem materializeCoeffs_mono [Fact p.Prime] (a : Coefficients p) (heap : HashConsSt p) :
    MonotonicSpec (Opt.Inline.materializeCoeffs a) heap fun _ _ ↦ True := by
  cases a with
  | nil => exact MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkConstant
  | cons t rest =>
    unfold Opt.Inline.materializeCoeffs
    refine MonotonicSpec.bind (materializeTerm_mono t heap) fun heap₁ init _ _ ↦ ?_
    exact materializeCoeffsAux_mono rest init heap₁

/-- Materializing a row always extends the heap monotonically. -/
theorem materializeRow_mono [Fact p.Prime] (q : NormalQuadratic p) (heap : HashConsSt p) :
    MonotonicSpec (Opt.Inline.materializeRow q) heap fun _ _ ↦ True := by
  unfold Opt.Inline.materializeRow
  split
  · exact materializeCoeffs_mono q.A heap
  · split
    · refine MonotonicSpec.bind (materializeCoeffs_mono q.A heap) fun heap₁ _ _ _ ↦ ?_
      refine MonotonicSpec.bind (materializeCoeffs_mono q.B heap₁) fun _ _ _ _ ↦ ?_
      exact MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkMul
    · refine MonotonicSpec.bind (materializeCoeffs_mono q.A heap) fun heap₁ _ _ _ ↦ ?_
      refine MonotonicSpec.bind (materializeCoeffs_mono q.B heap₁) fun heap₂ _ _ _ ↦ ?_
      refine MonotonicSpec.bind (MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkMul)
        fun heap₃ _ _ _ ↦ ?_
      refine MonotonicSpec.bind (materializeCoeffs_mono q.C heap₃) fun _ _ _ _ ↦ ?_
      exact MonotonicSpec.of_wellFormed HashConsM.wellFormed_mkSub

/-- Materializing a linear term gives its value on `fullWires T` and keeps variables below `T.size`. -/
theorem materializeTerm_spec [Fact p.Prime] {T : Array (ZMod p)} {heap : HashConsSt p}
    {t : ℕ × ZMod p} (ht : t.1 = 0 ∨ t.1 - 1 < T.size) :
    MonotonicSpec (Opt.Inline.materializeTerm t) heap fun heap' ref ↦
      VarsIn heap' ref (Set.Iio T.size) ∧
      [traceStore T, heap' | ref] = some (t.2 * fullWires T t.1) := by
  obtain ⟨i, c⟩ := t
  unfold Opt.Inline.materializeTerm
  dsimp only
  split
  · rename_i hi0
    have hi : i = 0 := beq_iff_eq.mp hi0
    subst hi
    refine (spec_mkConstant_both (traceStore T) (Set.Iio T.size) c heap).imp fun _ _ _ ⟨hv, he⟩ ↦
      ⟨hv, by simpa [fullWires] using he⟩
  · rename_i hi0
    have hi : i ≠ 0 := fun e ↦ hi0 (beq_iff_eq.mpr e)
    have hlt : i - 1 < T.size := ht.resolve_left hi
    have his : i - 1 + 1 = i := by omega
    have h1 : 1 < p := (Fact.out : p.Prime).one_lt
    split
    · rename_i hc1
      have hc : c = 1 := (ZMod.val_eq_one h1 c).mp (beq_iff_eq.mp hc1)
      subst hc
      refine (spec_mkVar_both hlt heap).imp fun _ _ _ ⟨hv, he⟩ ↦ ⟨hv, ?_⟩
      simpa [his] using he
    · refine MonotonicSpec.bind (spec_mkConstant_both (traceStore T) (Set.Iio T.size) c heap)
        fun heap₁ kc _ ⟨hkcV, hkcE⟩ ↦ ?_
      refine MonotonicSpec.bind (spec_mkVar_both hlt heap₁)
        fun heap₂ v h₂ ⟨hvV, hvE⟩ ↦ ?_
      have hkcV2 : VarsIn heap₂ kc (Set.Iio T.size) := hkcV.mono h₂
      have hkcE2 : [traceStore T, heap₂ | kc] = some c := by
        rw [eval_eq_some_of_wellFormed_of_isPrefixOf hkcV.1 h₂]; exact hkcE
      rw [his] at hvE
      exact spec_mkMul_both hkcV2 hkcE2 hvV hvE

/-- Accumulating linear terms preserves `VarsIn` and adds their values. -/
theorem materializeCoeffsAux_spec [Fact p.Prime] {T : Array (ZMod p)} :
    ∀ (a : Coefficients p) {heap : HashConsSt p} {acc : ExprRef} {accVal : ZMod p},
      VarsIn heap acc (Set.Iio T.size) →
      [traceStore T, heap | acc] = some accVal →
      (∀ t ∈ a, t.1 = 0 ∨ t.1 - 1 < T.size) →
      MonotonicSpec (Opt.Inline.materializeCoeffsAux acc a) heap fun heap' ref ↦
        VarsIn heap' ref (Set.Iio T.size) ∧
        [traceStore T, heap' | ref] = some (accVal + evalCoeffs (fullWires T) a)
  | [], heap, acc, accVal, hacc, hval, _ =>
    MonotonicSpec.pure ⟨hacc, by simpa [evalCoeffs] using hval⟩
  | t :: rest, heap, acc, accVal, hacc, hval, ha => by
    unfold Opt.Inline.materializeCoeffsAux
    refine MonotonicSpec.bind (materializeTerm_spec (ha t List.mem_cons_self))
      fun heap₁ term h₁ ⟨htermV, htermE⟩ ↦ ?_
    have hacc1 : VarsIn heap₁ acc (Set.Iio T.size) := hacc.mono h₁
    have hval1 : [traceStore T, heap₁ | acc] = some accVal := by
      rw [eval_eq_some_of_wellFormed_of_isPrefixOf hacc.1 h₁]; exact hval
    refine MonotonicSpec.bind (spec_mkAdd_both hacc1 hval1 htermV htermE)
      fun heap₂ sum _ ⟨hsumV, hsumE⟩ ↦ ?_
    refine (materializeCoeffsAux_spec rest hsumV hsumE
      fun s hs ↦ ha s (List.mem_cons_of_mem _ hs)).imp fun _ _ _ ⟨hv, he⟩ ↦ ⟨hv, ?_⟩
    rw [he, evalCoeffs]
    congr 1
    ring

/-- Materializing a linear combination gives its value on `fullWires T`. -/
theorem materializeCoeffs_spec [Fact p.Prime] {T : Array (ZMod p)} {heap : HashConsSt p}
    (a : Coefficients p) (ha : ∀ t ∈ a, t.1 = 0 ∨ t.1 - 1 < T.size) :
    MonotonicSpec (Opt.Inline.materializeCoeffs a) heap fun heap' ref ↦
      VarsIn heap' ref (Set.Iio T.size) ∧
      [traceStore T, heap' | ref] = some (evalCoeffs (fullWires T) a) := by
  cases a with
  | nil =>
    exact spec_mkConstant_both (traceStore T) (Set.Iio T.size) 0 heap
  | cons t rest =>
    unfold Opt.Inline.materializeCoeffs
    refine MonotonicSpec.bind (materializeTerm_spec (ha t List.mem_cons_self))
      fun heap₁ init _ ⟨hinitV, hinitE⟩ ↦ ?_
    refine (materializeCoeffsAux_spec rest hinitV hinitE
      fun s hs ↦ ha s (List.mem_cons_of_mem _ hs)).imp fun _ _ _ ⟨hv, he⟩ ↦ ⟨hv, ?_⟩
    simpa [evalCoeffs] using he

/-- Materializing a row gives `Poly4.eval (fullWires T) (ofQuadratic q)`. -/
theorem materializeRow_spec [Fact p.Prime] {T : Array (ZMod p)} {heap : HashConsSt p}
    (q : NormalQuadratic p) (hq : ∀ w ∈ Opt.Inline.wiresGe1 q, w - 1 < T.size) :
    MonotonicSpec (Opt.Inline.materializeRow q) heap fun heap' ref ↦
      VarsIn heap' ref (Set.Iio T.size) ∧
      [traceStore T, heap' | ref] = some (Opt.Poly4.eval (fullWires T) (Opt.Poly4.ofQuadratic q)) := by
  have hSide : ∀ (a : Coefficients p), (∀ t ∈ a, t ∈ q.A ++ q.B ++ q.C) →
      ∀ t ∈ a, t.1 = 0 ∨ t.1 - 1 < T.size := by
    intro a ha t ht
    by_cases h0 : t.1 = 0
    · exact Or.inl h0
    · refine Or.inr (hq t.1 ?_)
      unfold Opt.Inline.wiresGe1
      refine List.mem_filterMap.mpr ⟨t, ha t ht, ?_⟩
      simp [beq_false_of_ne h0]
  have hA := hSide q.A fun t ht ↦ List.mem_append_left _ (List.mem_append_left _ ht)
  have hB := hSide q.B fun t ht ↦ List.mem_append_left _ (List.mem_append_right _ ht)
  have hC := hSide q.C fun t ht ↦ List.mem_append_right _ ht
  have h0 : fullWires T 0 = 1 := rfl
  unfold Opt.Inline.materializeRow
  split
  · rename_i hlin
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hlin
    obtain ⟨hBeq, hCeq⟩ := hlin
    refine (materializeCoeffs_spec q.A hA).imp fun _ _ _ ⟨hv, he⟩ ↦ ⟨hv, ?_⟩
    rw [he, eval_poly4_ofQuadratic h0, hBeq, hCeq]
    simp [evalCoeffs, h0]
  · split
    · rename_i hC0
      have hCeq : q.C = [] := List.isEmpty_iff.mp hC0
      refine MonotonicSpec.bind (materializeCoeffs_spec q.A hA) fun heap₁ a _ ⟨haV, haE⟩ ↦ ?_
      refine MonotonicSpec.bind (materializeCoeffs_spec q.B hB) fun heap₂ b h₂ ⟨hbV, hbE⟩ ↦ ?_
      have haV2 := haV.mono h₂
      have haE2 : [traceStore T, heap₂ | a] = some (evalCoeffs (fullWires T) q.A) := by
        rw [eval_eq_some_of_wellFormed_of_isPrefixOf haV.1 h₂]; exact haE
      refine (spec_mkMul_both haV2 haE2 hbV hbE).imp fun _ _ _ ⟨hv, hm⟩ ↦ ⟨hv, ?_⟩
      rw [hm, eval_poly4_ofQuadratic h0, hCeq]
      simp [evalCoeffs]
    · refine MonotonicSpec.bind (materializeCoeffs_spec q.A hA) fun heap₁ a _ ⟨haV, haE⟩ ↦ ?_
      refine MonotonicSpec.bind (materializeCoeffs_spec q.B hB) fun heap₂ b h₂ ⟨hbV, hbE⟩ ↦ ?_
      have haV2 := haV.mono h₂
      have haE2 : [traceStore T, heap₂ | a] = some (evalCoeffs (fullWires T) q.A) := by
        rw [eval_eq_some_of_wellFormed_of_isPrefixOf haV.1 h₂]; exact haE
      refine MonotonicSpec.bind (spec_mkMul_both haV2 haE2 hbV hbE)
        fun heap₃ prod _ ⟨hprodV, hprodE⟩ ↦ ?_
      refine MonotonicSpec.bind (materializeCoeffs_spec q.C hC) fun heap₄ c h₄ ⟨hcV, hcE⟩ ↦ ?_
      have hprodV4 := hprodV.mono h₄
      have hprodE4 : [traceStore T, heap₄ | prod] =
          some (evalCoeffs (fullWires T) q.A * evalCoeffs (fullWires T) q.B) := by
        rw [eval_eq_some_of_wellFormed_of_isPrefixOf hprodV.1 h₄]; exact hprodE
      refine (spec_mkSub_both hprodV4 hprodE4 hcV hcE).imp fun _ _ _ ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩
      rw [hs, eval_poly4_ofQuadratic h0]

/-! ### Memo and rewrite invariants -/

/-- Every marked wire is boolean on `fullWires T`. -/
def BoolsSound [Fact p.Prime] (T : Array (ZMod p)) (bools : Array Bool) : Prop :=
  ∀ b, bools[b]?.getD false = true → fullWires T b * fullWires T b = fullWires T b

/-- Every recorded definition agrees with `fullWires T` and stays within `T.size`. -/
def DefsSound [Fact p.Prime] (T : Array (ZMod p)) (defs : Std.HashMap ℕ (Opt.Poly4 p)) : Prop :=
  ∀ y P, defs[y]? = some P →
    PolyVarsIn (Set.Iio T.size) P ∧ fullWires T y = Opt.Poly4.eval (fullWires T) P

/-- Every memo entry agrees with `σ` whenever the node reads slots below `T.size`. -/
def MemoSound [Fact p.Prime] (σ : HashConsSt p) (T : Array (ZMod p))
    (memo : Std.HashMap ExprRef (Opt.Poly4 p)) : Prop :=
  ∀ r f, memo[r]? = some f → VarsIn σ r (Set.Iio T.size) →
    PolyVarsIn (Set.Iio T.size) f ∧
    ∀ val, [traceStore T, σ | r] = some val → Opt.Poly4.eval (fullWires T) f = val

/-- Marking a proved boolean wire preserves `BoolsSound`. -/
theorem markBool_sound [Fact p.Prime] {T : Array (ZMod p)} {bools : Array Bool} {b : ℕ}
    (hb : BoolsSound T bools) (hwb : fullWires T b * fullWires T b = fullWires T b) :
    BoolsSound T (Opt.Inline.markBool bools b) := by
  intro i hi
  unfold Opt.Inline.markBool at hi
  by_cases hlt : b < bools.size
  · rw [if_pos hlt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hi
    split at hi
    · rename_i heq
      subst heq
      exact hwb
    · exact hb i hi
  · rw [if_neg hlt] at hi
    have hgrow : ∀ k (arr : Array Bool),
        (∀ x, arr[x]?.getD false = true → fullWires T x * fullWires T x = fullWires T x) →
        ∀ x, (Opt.foldRange bools.size k arr fun a _ ↦ a.push false)[x]?.getD false = true →
          fullWires T x * fullWires T x = fullWires T x := by
      intro k arr harr
      refine foldRange_inv
        (fun a : Array Bool ↦ ∀ x, a[x]?.getD false = true →
          fullWires T x * fullWires T x = fullWires T x) harr fun _ _ a ha x hx ↦ ?_
      rw [Array.getElem?_push] at hx
      split at hx
      · simp at hx
      · exact ha x hx
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hi
    split at hi
    · rename_i heq
      subst heq
      exact hwb
    · exact hgrow (b + 1) bools hb i hi

/-- Inserting a valid entry preserves `MemoSound`. -/
private theorem memoSound_insert [Fact p.Prime] {σ : HashConsSt p} {T : Array (ZMod p)}
    {memo : Std.HashMap ExprRef (Opt.Poly4 p)} {r : ExprRef} {f : Opt.Poly4 p}
    (hm : MemoSound σ T memo)
    (hf : VarsIn σ r (Set.Iio T.size) →
      PolyVarsIn (Set.Iio T.size) f ∧
      ∀ val, [traceStore T, σ | r] = some val → Opt.Poly4.eval (fullWires T) f = val) :
    MemoSound σ T (memo.insert r f) := by
  intro r' f' hget hr'
  rw [Std.HashMap.getElem?_insert] at hget
  split at hget
  · rename_i heq
    have hrr : r = r' := beq_iff_eq.mp heq
    subst hrr
    obtain rfl := Option.some.inj hget
    exact hf hr'
  · exact hm r' f' hget hr'

/-- `stepPoly4` preserves `MemoSound`. -/
theorem stepPoly4_sound [Fact p.Prime] {σ : HashConsSt p} {T : Array (ZMod p)}
    {isBool : ℕ → Bool} {defs : Std.HashMap ℕ (Opt.Poly4 p)} {useDefs : Bool}
    {memo : Std.HashMap ExprRef (Opt.Poly4 p)} (r : ExprRef)
    (hbool : ∀ b, isBool b = true → fullWires T b * fullWires T b = fullWires T b)
    (hdefs : useDefs = true → DefsSound T defs) (hm : MemoSound σ T memo) :
    MemoSound σ T (Opt.Inline.stepPoly4 σ isBool defs useDefs memo r) := by
  unfold Opt.Inline.stepPoly4
  cases hd : σ.exprs[r]? with
  | none => exact hm
  | some node =>
    cases node with
    | c k =>
      refine memoSound_insert hm fun _ ↦ ⟨polyVarsIn_const k, fun val hv ↦ ?_⟩
      have hvk := eq_of_getElem?_c hv k hd
      rw [eval_poly4_const, hvk]
    | v s =>
      dsimp only
      refine memoSound_insert hm fun hr ↦ ?_
      have hs : s < T.size := by simpa [Set.mem_Iio] using mem_of_varsIn_var hr hd
      have hev := eval_of_getElem?_v hd hs
      cases useDefs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨polyVarsIn_var_succ hs, fun val hv ↦ ?_⟩
        rw [hev, Option.some.injEq] at hv
        rw [eval_poly4_var_pos _ (Nat.succ_pos s), hv]
      | true =>
        simp only [↓reduceIte]
        cases hdef : defs[s + 1]? with
        | none =>
          simp only [Option.getD_none]
          refine ⟨polyVarsIn_var_succ hs, fun val hv ↦ ?_⟩
          rw [hev, Option.some.injEq] at hv
          rw [eval_poly4_var_pos _ (Nat.succ_pos s), hv]
        | some P =>
          simp only [Option.getD_some]
          obtain ⟨hPv, hPe⟩ := hdefs rfl (s + 1) P hdef
          refine ⟨hPv, fun val hv ↦ ?_⟩
          rw [hev, Option.some.injEq] at hv
          rw [← hPe, hv]
    | binary_op l r' op =>
      dsimp only
      cases hml : memo[l]? with
      | none => exact hm
      | some fL =>
        cases hmr : memo[r']? with
        | none => exact hm
        | some fR =>
          have hbin : ∀ (hr : VarsIn σ r (Set.Iio T.size)),
              PolyVarsIn (Set.Iio T.size) fL ∧ PolyVarsIn (Set.Iio T.size) fR ∧
              ∀ val, [traceStore T, σ | r] = some val →
                ∃ a b, Opt.Poly4.eval (fullWires T) fL = a ∧
                  Opt.Poly4.eval (fullWires T) fR = b ∧ Opt.Cfold.apply op a b = val := by
            intro hr
            obtain ⟨hlV, hrV⟩ := varsIn_binary_children hr hd
            obtain ⟨hLv, hLe⟩ := hm l fL hml hlV
            obtain ⟨hRv, hRe⟩ := hm r' fR hmr hrV
            refine ⟨hLv, hRv, fun val hv ↦ ?_⟩
            obtain ⟨a, b, ha, hb, rfl⟩ := eval_binary_eq_some hr.1 hd hlV.1 hrV.1 hv
            exact ⟨a, b, hLe a ha, hRe b hb, rfl⟩
          cases op with
          | add =>
            dsimp only
            split
            · refine memoSound_insert hm fun hr ↦ ?_
              obtain ⟨hLv, hRv, hop⟩ := hbin hr
              refine ⟨polyVarsIn_add hLv hRv, fun val hv ↦ ?_⟩
              obtain ⟨a, b, rfl, rfl, rfl⟩ := hop val hv
              exact eval_poly4_add _ fL fR
            · exact hm
          | sub =>
            dsimp only
            split
            · refine memoSound_insert hm fun hr ↦ ?_
              obtain ⟨hLv, hRv, hop⟩ := hbin hr
              refine ⟨polyVarsIn_sub hLv hRv, fun val hv ↦ ?_⟩
              obtain ⟨a, b, rfl, rfl, rfl⟩ := hop val hv
              exact eval_poly4_sub _ fL fR
            · exact hm
          | mul =>
            dsimp only
            cases hmul : Opt.Poly4.mul? fL fR with
            | none => exact hm
            | some f =>
              refine memoSound_insert hm fun hr ↦ ?_
              obtain ⟨hLv, hRv, hop⟩ := hbin hr
              refine ⟨polyVarsIn_reduceBool isBool (polyVarsIn_mul? hLv hRv hmul), fun val hv ↦ ?_⟩
              obtain ⟨a, b, rfl, rfl, rfl⟩ := hop val hv
              rw [eval_reduceBool _ isBool hbool, eval_poly4_mul? _ hmul]
              rfl

/-- `evalTopoPoly4` builds a sound memo table. -/
theorem evalTopoPoly4_sound [Fact p.Prime] {σ : HashConsSt p} {T : Array (ZMod p)}
    {isBool : ℕ → Bool} {defs : Std.HashMap ℕ (Opt.Poly4 p)} {useDefs : Bool}
    (topo : Array ExprRef)
    (hbool : ∀ b, isBool b = true → fullWires T b * fullWires T b = fullWires T b)
    (hdefs : useDefs = true → DefsSound T defs) :
    MemoSound σ T (Opt.Inline.evalTopoPoly4 σ isBool defs useDefs topo) := by
  unfold Opt.Inline.evalTopoPoly4
  refine foldIdx_inv (MemoSound σ T) (fun r f h ↦ by simp at h) fun i _ memo hm ↦
    stepPoly4_sound topo[i] hbool hdefs hm

/-- If `rowForPoly? f = some q` and `PolyVarsIn (Set.Iio T.size) f`, then `q`'s wires fit `T` and `q` matches `f`. -/
theorem rowForPoly?_spec [Fact p.Prime] {T : Array (ZMod p)} {f : Opt.Poly4 p}
    {q : NormalQuadratic p} (hf : PolyVarsIn (Set.Iio T.size) f)
    (h : Opt.Inline.rowForPoly? f = some q) :
    (∀ w ∈ Opt.Inline.wiresGe1 q, w - 1 < T.size) ∧
      ∀ w, Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) = Opt.Poly4.eval w f := by
  unfold Opt.Inline.rowForPoly? at h
  dsimp only at h
  cases hrow : Opt.Poly4.toRow? (Opt.Poly4.maxVar f + 1) f with
  | none => rw [hrow] at h; cases h
  | some q' =>
    rw [hrow] at h
    dsimp only at h
    split at h
    · rename_i hall
      obtain rfl := Option.some.inj h
      refine ⟨fun w hw ↦ ?_, (toRow?_spec hrow).2⟩
      have hmem : w ∈ Opt.Poly4.vars f := by
        have := (List.all_eq_true.mp hall) w hw
        exact List.contains_iff_mem.mp this
      exact (polyVarsIn_mem_vars hf hmem).2
    · cases h

/-- A node in `VarsIn σ r (Set.Iio T.size)` evaluates to some value under `traceStore T`. -/
private theorem eval_isSome_of_varsIn {σ : HashConsSt p} {T : Array (ZMod p)} {r : ExprRef}
    (hr : VarsIn σ r (Set.Iio T.size)) : ∃ val, [traceStore T, σ | r] = some val := by
  have hsome : ([traceStore T, σ | r]).isSome := by
    rw [eval_isSome_iff hr.1]
    intro v hv
    exact mem_traceStore_iff.mpr (hr.2 hv)
  exact Option.isSome_iff_exists.mp hsome

/-- Rewrite map invariant for `rewriteAssertion`. -/
private def RewriteInv [Fact p.Prime] (σ heap : HashConsSt p) (T : Array (ZMod p))
    (rewritten : Std.HashMap ExprRef ExprRef) : Prop :=
  MonotonicExt σ heap ∧
  ∀ r r', rewritten[r]? = some r' → VarsIn σ r (Set.Iio T.size) →
    VarsIn heap r' (Set.Iio T.size) ∧ [traceStore T, heap | r'] = [traceStore T, σ | r]

/-- Monotonic heap growth preserves `RewriteInv`. -/
private theorem rewriteInv_mono [Fact p.Prime] {σ heap heap' : HashConsSt p}
    {T : Array (ZMod p)} {rewritten : Std.HashMap ExprRef ExprRef}
    (h : RewriteInv σ heap T rewritten) (hx : MonotonicExt heap heap') :
    RewriteInv σ heap' T rewritten := by
  refine ⟨h.1.trans hx, fun r r' hget hr ↦ ?_⟩
  obtain ⟨hv, he⟩ := h.2 r r' hget hr
  refine ⟨hv.mono hx, ?_⟩
  rw [eval_eq_some_of_wellFormed_of_isPrefixOf hv.1 hx, he]

/-- Looking up `rewritten.getD r r` keeps `VarsIn` and value. -/
private theorem rewriteInv_getD [Fact p.Prime] {σ heap : HashConsSt p} {T : Array (ZMod p)}
    {rewritten : Std.HashMap ExprRef ExprRef} (h : RewriteInv σ heap T rewritten)
    {r : ExprRef} (hr : VarsIn σ r (Set.Iio T.size)) :
    VarsIn heap ((rewritten[r]?).getD r) (Set.Iio T.size) ∧
      [traceStore T, heap | (rewritten[r]?).getD r] = [traceStore T, σ | r] := by
  cases hget : rewritten[r]? with
  | none =>
    refine ⟨hr.mono h.1, ?_⟩
    exact eval_eq_some_of_wellFormed_of_isPrefixOf hr.1 h.1
  | some r' =>
    exact h.2 r r' hget hr

/-- Inserting a valid rewritten ref preserves `RewriteInv`. -/
private theorem rewriteInv_insert [Fact p.Prime] {σ heap heap' : HashConsSt p}
    {T : Array (ZMod p)} {rewritten : Std.HashMap ExprRef ExprRef} {r ref : ExprRef}
    (h : RewriteInv σ heap T rewritten) (hx : MonotonicExt heap heap')
    (href : VarsIn σ r (Set.Iio T.size) →
      VarsIn heap' ref (Set.Iio T.size) ∧ [traceStore T, heap' | ref] = [traceStore T, σ | r]) :
    RewriteInv σ heap' T (rewritten.insert r ref) := by
  have h' := rewriteInv_mono h hx
  refine ⟨h'.1, fun r₁ r₂ hget hr₁ ↦ ?_⟩
  rw [Std.HashMap.getElem?_insert] at hget
  split at hget
  · rename_i heq
    have hrr : r = r₁ := beq_iff_eq.mp heq
    subst hrr
    obtain rfl := Option.some.inj hget
    exact href hr₁
  · exact h'.2 r₁ r₂ hget hr₁

/-- `rewriteAssertion` extends `heap` unconditionally and preserves `root`'s value under sound facts. -/
theorem rewriteAssertion_sound [Fact p.Prime] {σ heap : HashConsSt p} {T : Array (ZMod p)}
    {isBool : ℕ → Bool} {defs : Std.HashMap ℕ (Opt.Poly4 p)} {topo : Array ExprRef}
    {memoPlain : Std.HashMap ExprRef (Opt.Poly4 p)} {root : ExprRef} {origins : Array ExprRef}
    (hext : MonotonicExt σ heap) :
    let res := Opt.Inline.rewriteAssertion σ isBool defs topo memoPlain root heap origins
    MonotonicExt heap res.2.1 ∧
      ((∀ b, isBool b = true → fullWires T b * fullWires T b = fullWires T b) →
        DefsSound T defs →
        MemoSound σ T memoPlain →
        VarsIn σ root (Set.Iio T.size) →
        VarsIn res.2.1 res.1 (Set.Iio T.size) ∧
          [traceStore T, res.2.1 | res.1] = [traceStore T, σ | root]) := by
  unfold Opt.Inline.rewriteAssertion
  dsimp only
  split
  · split
    · refine ⟨MonotonicExt.refl heap, fun _ _ _ hr ↦ ?_⟩
      exact ⟨hr.mono hext, eval_eq_some_of_wellFormed_of_isPrefixOf hr.1 hext⟩
    · cases hm : memoPlain[root]? with
      | none =>
        refine ⟨MonotonicExt.refl heap, fun _ _ _ hr ↦ ?_⟩
        exact ⟨hr.mono hext, eval_eq_some_of_wellFormed_of_isPrefixOf hr.1 hext⟩
      | some f =>
        dsimp only
        split
        · cases hrow : Opt.Inline.rowForPoly? f with
          | none =>
            refine ⟨MonotonicExt.refl heap, fun _ _ _ hr ↦ ?_⟩
            exact ⟨hr.mono hext, eval_eq_some_of_wellFormed_of_isPrefixOf hr.1 hext⟩
          | some q =>
            dsimp only
            unfold Opt.Inline.runWithOrigin
            rcases hrun : (Opt.Inline.materializeRow q).run heap with ⟨ref, heap'⟩
            dsimp only
            refine ⟨(materializeRow_mono q heap).of_run hrun |>.1, fun _ _ hmp hr ↦ ?_⟩
            obtain ⟨hfv, hfe⟩ := hmp root f hm hr
            obtain ⟨hqw, hqe⟩ := rowForPoly?_spec hfv hrow
            obtain ⟨val, hve⟩ := eval_isSome_of_varsIn hr
            have hspec := (materializeRow_spec (T := T) (heap := heap) q hqw).of_run hrun
            refine ⟨hspec.2.1, ?_⟩
            rw [hspec.2.2, hqe, hfe val hve, hve]
        · refine ⟨MonotonicExt.refl heap, fun _ _ _ hr ↦ ?_⟩
          exact ⟨hr.mono hext, eval_eq_some_of_wellFormed_of_isPrefixOf hr.1 hext⟩
  · let memoDefs := if defs.isEmpty then {} else Opt.Inline.evalTopoPoly4 σ isBool defs true topo
    let RwAcc := Std.HashMap ExprRef ExprRef × Std.HashMap ExprRef Opt.Inline.AstRank ×
      HashConsSt p × Array ExprRef
    let out : RwAcc := Opt.foldIdx topo
      (({} : Std.HashMap ExprRef ExprRef), ({} : Std.HashMap ExprRef Opt.Inline.AstRank),
        heap, origins)
      fun (rewritten, ranks, heap, origins) r _ ↦
        match σ.exprs[r]? with
        | some (.c _) => (rewritten, ranks.insert r .const, heap, origins)
        | some (.v _) => (rewritten, ranks.insert r .affine, heap, origins)
        | some (.binary_op l r' op) =>
          let l' := (rewritten[l]?).getD l
          let r'' := (rewritten[r']?).getD r'
          let rl := (ranks[l]?).getD .nonRank1
          let rr := (ranks[r']?).getD .nonRank1
          let curRank := Opt.Inline.combineRank op l' r'' rl rr
          let tryMat (f? : Option (Opt.Poly4 p)) (allowQuadCollapse : Bool) :
              Option (NormalQuadratic p) :=
            match f? with
            | some f =>
              if curRank == .nonRank1 ||
                  (allowQuadCollapse && curRank == .quad && Opt.Poly4.maxDeg f ≤ 1) then
                Opt.Inline.rowForPoly? f
              else none
            | none => none
          let mat? :=
            match tryMat memoPlain[r]? true with
            | some q => some q
            | none => if curRank == .nonRank1 then tryMat memoDefs[r]? false else none
          match mat? with
          | some q =>
            let (ref, heap, origins) :=
              Opt.Inline.runWithOrigin r (Opt.Inline.materializeRow q) heap origins
            (rewritten.insert r ref, ranks.insert r (Opt.Inline.rankOfRow q), heap, origins)
          | none =>
            if l' != l || r'' != r' then
              let (ref, heap, origins) :=
                Opt.Inline.runWithOrigin r (HashConsM.saveExpr (.binary_op l' r'' op))
                  heap origins
              (rewritten.insert r ref, ranks.insert r curRank, heap, origins)
            else
              (rewritten, ranks.insert r curRank, heap, origins)
        | none => (rewritten, ranks, heap, origins)
    have hfold :
        MonotonicExt heap out.2.2.1 ∧
          ((∀ b, isBool b = true → fullWires T b * fullWires T b = fullWires T b) →
            DefsSound T defs →
            MemoSound σ T memoPlain →
            RewriteInv σ out.2.2.1 T out.1) := by
      refine foldIdx_inv
        (fun acc : RwAcc ↦ MonotonicExt heap acc.2.2.1 ∧
          ((∀ b, isBool b = true → fullWires T b * fullWires T b = fullWires T b) →
            DefsSound T defs →
            MemoSound σ T memoPlain →
            RewriteInv σ acc.2.2.1 T acc.1))
        ⟨MonotonicExt.refl heap, fun _ _ _ ↦ ⟨hext, fun r r' h ↦ by simp at h⟩⟩ ?_
      intro idx hidx acc ⟨hmono, hinv⟩
      obtain ⟨rewritten, ranks, heap₁, origins₁⟩ := acc
      set r := topo[idx]
      dsimp only at hmono hinv ⊢
      cases hd : σ.exprs[r]? with
      | none => exact ⟨hmono, hinv⟩
      | some node =>
        cases node with
        | c _ => exact ⟨hmono, hinv⟩
        | v _ => exact ⟨hmono, hinv⟩
        | binary_op l r' op =>
          dsimp only
          set l' := (rewritten[l]?).getD l
          set r'' := (rewritten[r']?).getD r'
          set rl := (ranks[l]?).getD .nonRank1
          set rr := (ranks[r']?).getD .nonRank1
          set curRank := Opt.Inline.combineRank op l' r'' rl rr
          let tryMat (f? : Option (Opt.Poly4 p)) (allowQuadCollapse : Bool) :
              Option (NormalQuadratic p) :=
            match f? with
            | some f =>
              if curRank == .nonRank1 ||
                  (allowQuadCollapse && curRank == .quad && Opt.Poly4.maxDeg f ≤ 1) then
                Opt.Inline.rowForPoly? f
              else none
            | none => none
          have hTryMat : ∀ (f? : Option (Opt.Poly4 p)) (allow : Bool) (q : NormalQuadratic p),
              tryMat f? allow = some q → ∃ f, f? = some f ∧ Opt.Inline.rowForPoly? f = some q := by
            intro f? allow q htm
            cases f? with
            | none => cases htm
            | some f =>
              dsimp only [tryMat] at htm
              split at htm
              · exact ⟨f, rfl, htm⟩
              · cases htm
          cases hmat : (match tryMat memoPlain[r]? true with
            | some q => some q
            | none => if curRank == Opt.Inline.AstRank.nonRank1 then tryMat memoDefs[r]? false else none) with
          | some q =>
            dsimp only
            unfold Opt.Inline.runWithOrigin
            rcases hrun : (Opt.Inline.materializeRow q).run heap₁ with ⟨ref, heap₂⟩
            dsimp only
            have hstep : MonotonicExt heap₁ heap₂ := (materializeRow_mono q heap₁).of_run hrun |>.1
            refine ⟨hmono.trans hstep, fun hbool hdefs hmp ↦ ?_⟩
            have hmd : MemoSound σ T memoDefs := by
              dsimp only [memoDefs]
              split
              · intro _ _ h; simp at h
              · exact evalTopoPoly4_sound topo hbool (fun _ ↦ hdefs)
            have hex : ∃ f, (memoPlain[r]? = some f ∨ memoDefs[r]? = some f) ∧
                Opt.Inline.rowForPoly? f = some q := by
              cases h1 : tryMat memoPlain[r]? true with
              | some q1 =>
                rw [h1] at hmat
                obtain rfl := Option.some.inj hmat
                obtain ⟨f, hf, hr⟩ := hTryMat _ _ _ h1
                exact ⟨f, Or.inl hf, hr⟩
              | none =>
                rw [h1] at hmat
                by_cases hcr : (curRank == Opt.Inline.AstRank.nonRank1) = true
                · simp only [hcr, ↓reduceIte] at hmat
                  obtain ⟨f, hf, hr⟩ := hTryMat _ _ _ hmat
                  exact ⟨f, Or.inr hf, hr⟩
                · simp [hcr] at hmat
            obtain ⟨f, hfmem, hrow⟩ := hex
            refine rewriteInv_insert (hinv hbool hdefs hmp) hstep fun hr ↦ ?_
            have hms : PolyVarsIn (Set.Iio T.size) f ∧
                ∀ val, [traceStore T, σ | r] = some val → Opt.Poly4.eval (fullWires T) f = val := by
              rcases hfmem with h1 | h2
              · exact hmp r f h1 hr
              · exact hmd r f h2 hr
            obtain ⟨hqw, hqe⟩ := rowForPoly?_spec hms.1 hrow
            obtain ⟨val, hve⟩ := eval_isSome_of_varsIn hr
            have hspec := (materializeRow_spec (T := T) (heap := heap₁) q hqw).of_run hrun
            refine ⟨hspec.2.1, ?_⟩
            rw [hspec.2.2, hqe, hms.2 val hve, hve]
          | none =>
            by_cases hlr : (l' != l || r'' != r') = true
            · simp only [hlr, ↓reduceIte]
              unfold Opt.Inline.runWithOrigin
              rcases hrun : (HashConsM.saveExpr (.binary_op l' r'' op)).run heap₁ with ⟨ref, heap₂⟩
              dsimp only
              have hstep : MonotonicExt heap₁ heap₂ := by
                have := saveExpr_binary_mono (heap := heap₁) l' r'' op
                rw [hrun] at this
                exact this
              refine ⟨hmono.trans hstep, fun hbool hdefs hmp ↦ ?_⟩
              have hrw := hinv hbool hdefs hmp
              refine rewriteInv_insert hrw hstep fun hr ↦ ?_
              obtain ⟨hlV, hrV⟩ := varsIn_binary_children hr hd
              obtain ⟨hl'V, hl'E⟩ := rewriteInv_getD hrw hlV
              obtain ⟨hr''V, hr''E⟩ := rewriteInv_getD hrw hrV
              obtain ⟨val, hve⟩ := eval_isSome_of_varsIn hr
              obtain ⟨a, b, ha, hb, rfl⟩ := eval_binary_eq_some hr.1 hd hlV.1 hrV.1 hve
              have hspec := (spec_saveExpr_binary_vars (op := op) hl'V hr''V).of_run hrun
              refine ⟨hspec.2.1, ?_⟩
              rw [hspec.2.2 (traceStore T) a b (hl'E.trans ha) (hr''E.trans hb), hve]
            · simp only [hlr]
              exact ⟨hmono, hinv⟩
    have hres : ∀ (flag : Bool),
        let res := if flag then (root, heap, origins)
          else ((out.1[root]?).getD root, out.2.2.1, out.2.2.2)
        MonotonicExt heap res.2.1 ∧
          ((∀ b, isBool b = true → fullWires T b * fullWires T b = fullWires T b) →
            DefsSound T defs → MemoSound σ T memoPlain → VarsIn σ root (Set.Iio T.size) →
            VarsIn res.2.1 res.1 (Set.Iio T.size) ∧
              [traceStore T, res.2.1 | res.1] = [traceStore T, σ | root]) := by
      intro flag
      cases flag
      · exact ⟨hfold.1, fun hbool hdefs hmp hr ↦ rewriteInv_getD (hfold.2 hbool hdefs hmp) hr⟩
      · exact ⟨MonotonicExt.refl heap, fun _ _ _ hr ↦
          ⟨hr.mono hext, eval_eq_some_of_wellFormed_of_isPrefixOf hr.1 hext⟩⟩
    exact hres (out.2.1[root]?.getD .nonRank1 == .nonRank1)

/-! ### Fact extraction helpers -/

/-- Soundness of updating `bools` from `bitWireOf?`. -/
private theorem bitWireOf?_sound [Fact p.Prime] {T : Array (ZMod p)} {bools : Array Bool}
    {f : Opt.Poly4 p} (hb : BoolsSound T bools) (hf0 : Opt.Poly4.eval (fullWires T) f = 0) :
    BoolsSound T (match Opt.Inline.bitWireOf? f with
      | some b => Opt.Inline.markBool bools b
      | none => bools) := by
  cases hbw : Opt.Inline.bitWireOf? f with
  | none => exact hb
  | some b =>
    unfold Opt.Inline.bitWireOf? at hbw
    cases f with
    | nil => cases hbw
    | cons t1 rest =>
      cases t1 with
      | mk m1 k1 =>
        cases m1 with
        | nil => cases hbw
        | cons b1 m1' =>
          cases m1' with
          | cons _ _ => cases hbw
          | nil =>
            cases rest with
            | nil => cases hbw
            | cons t2 rest2 =>
              cases rest2 with
              | cons _ _ => cases hbw
              | nil =>
                by_cases hbc : Opt.Inline.isBitConstraint [([b1], k1), t2] b1 k1 = true
                · simp only [hbc, ↓reduceIte, Option.some.injEq] at hbw
                  subst hbw
                  unfold Opt.Inline.isBitConstraint at hbc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbc
                  exact markBool_sound hb (bitRow_bool hbc.1.1 hbc.1.2 hbc.2 hf0)
                · simp [hbc] at hbw

/-- Soundness of `matchIsZeroPair?`, the extracted flag wire is boolean. -/
private theorem matchIsZeroPair?_sound [Fact p.Prime] {T : Array (ZMod p)}
    {fPrev f A E : Opt.Poly4 p} {o : ℕ} {k1 k2 : ZMod p}
    (hfPrev0 : Opt.Poly4.eval (fullWires T) fPrev = 0)
    (hf0 : Opt.Poly4.eval (fullWires T) f = 0)
    (hiz : Opt.Inline.matchIsZeroPair? fPrev f = some (o, A, E, k1, k2)) :
    fullWires T o * fullWires T o = fullWires T o := by
  unfold Opt.Inline.matchIsZeroPair? at hiz
  obtain ⟨o', _, hfind⟩ := List.exists_of_findSome?_eq_some hiz
  dsimp only at hfind
  split at hfind
  · cases hfind
  · split at hfind
    · cases hfind
    · cases hq : Opt.Inline.solveQuotientLinear? (p := p) _ _ with
      | none => rw [hq] at hfind; cases hfind
      | some A' =>
        rw [hq] at hfind
        dsimp only at hfind
        by_cases hval : Opt.Inline.isValidIsZeroPair fPrev f A'
            (Opt.Poly4.canonical (f.map fun (m, c) ↦ (m.erase o', c))) o'
            (-Opt.Poly4.coeffOf [o'] fPrev) 1 = true
        · simp only [hval, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfind
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfind
          unfold Opt.Inline.isValidIsZeroPair at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          exact isZeroPair_bool hval.1.1.1.1 hval.1.1.1.2 hval.1.1.2 hval.1.2 hval.2 hfPrev0 hf0
        · simp [hval] at hfind

/-- Soundness of `extractDef?`, the extracted polynomial has bounded wires and agrees with `y`. -/
private theorem extractDef?_sound [Fact p.Prime] {T : Array (ZMod p)} {f P : Opt.Poly4 p} {y : ℕ}
    (hfv : PolyVarsIn (Set.Iio T.size) f) (hf0 : Opt.Poly4.eval (fullWires T) f = 0)
    (h : Opt.Inline.extractDef? f = some (y, P)) :
    0 < y ∧ PolyVarsIn (Set.Iio T.size) P ∧
      fullWires T y = Opt.Poly4.eval (fullWires T) P ∧
      ∃ k : ZMod p, k.val != 0 ∧
        (Opt.Poly4.sub f (Opt.Poly4.scale k (Opt.Poly4.sub (Opt.Poly4.var y) P))).isEmpty = true := by
  unfold Opt.Inline.extractDef? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i y0 hy0eq
      split at h
      · cases h
      · split at h
        · rename_i hcond
          obtain ⟨hy0, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rw [hy0] at hcond ⊢
          simp only [Bool.and_eq_true] at hcond
          unfold Opt.Inline.isWireDef at hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hy : 0 < y := hcond.2.1.1.1
          have hk : (Opt.Poly4.coeffOf [y] f).val != 0 := hcond.2.1.1.2
          have heq := hcond.2.2
          have hwy := wireDef_eq hy hk heq hf0
          have hyIn : y - 1 < T.size := by
            have hk0 : Opt.Poly4.coeffOf [y] f ≠ 0 := fun e ↦ by simp [e] at hk
            unfold Opt.Poly4.coeffOf at hk0
            cases hfnd : f.find? (fun (m', _) ↦ m' == [y]) with
            | none => simp [hfnd] at hk0
            | some tc =>
              have hmem := List.mem_of_find?_eq_some hfnd
              have hpred := List.find?_some hfnd
              have hm : tc.1 = [y] := beq_iff_eq.mp hpred
              exact (hfv tc hmem y (hm ▸ List.mem_cons_self)).2
          have hPvVar : PolyVarsIn (Set.Iio T.size) (Opt.Poly4.var (p := p) y) := by
            have hy1 : y = (y - 1) + 1 := by omega
            rw [hy1]
            exact polyVarsIn_var_succ hyIn
          have hPv := polyVarsIn_scale (-Opt.inv (Opt.Poly4.coeffOf [y] f))
            (polyVarsIn_sub hfv (polyVarsIn_scale (Opt.Poly4.coeffOf [y] f) hPvVar))
          exact ⟨hy, hPv, hwy, _, hk, heq⟩
        · cases h

/-! ### Assertion loop invariant and main theorem -/

/-- Prefix-justified invariant across `stepAssertion`. -/
private structure CsInv [Fact p.Prime] (cs : ConstraintSystem p) (T : Array (ZMod p))
    (k : ℕ) (st : Opt.Inline.CsState p) : Prop where
  size : st.eq0s.size = k
  ext : MonotonicExt cs.σ st.heap
  facts : (∀ j < k, ∀ r, cs.eq0s[j]? = some r → [traceStore T, cs.σ | r] = some 0) →
    BoolsSound T st.bools ∧ DefsSound T st.defs ∧
      ∀ f, st.prevPoly = some f → Opt.Poly4.eval (fullWires T) f = 0
  eqv : ∀ a < k,
    (∀ j < a, ∀ r, cs.eq0s[j]? = some r → [traceStore T, cs.σ | r] = some 0) →
    ∀ r r', cs.eq0s[a]? = some r → st.eq0s[a]? = some r' →
      [traceStore T, st.heap | r'] = [traceStore T, cs.σ | r]

/-- One step of `stepAssertion` preserves `CsInv`. -/
private theorem stepAssertion_inv [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (hvb : cs.VarsBelow T.size) {k : ℕ} (hk : k < cs.eq0s.size) {st : Opt.Inline.CsState p}
    (hinv : CsInv cs T k st) :
    CsInv cs T (k + 1) (Opt.Inline.stepAssertion cs.σ st cs.eq0s[k]) := by
  rcases st with ⟨eq0s, heap, origins, bools, defs, prevPoly⟩
  have hsize := hinv.size
  have hext := hinv.ext
  have hfacts := hinv.facts
  have heqv := hinv.eqv
  dsimp only at hsize hext hfacts heqv
  unfold Opt.Inline.stepAssertion
  dsimp only
  set root := cs.eq0s[k]
  set isBool : ℕ → Bool := fun b ↦ bools[b]?.getD false
  set topo := Opt.Inline.collectTopo cs.σ root
  set memoPlain := Opt.Inline.evalTopoPoly4 cs.σ isBool {} false topo
  rcases hrw : Opt.Inline.rewriteAssertion cs.σ isBool defs topo memoPlain root heap origins with
    ⟨root', heap', origins'⟩
  have hrwSpec := rewriteAssertion_sound (σ := cs.σ) (heap := heap) (T := T)
    (isBool := isBool) (defs := defs) (topo := topo) (memoPlain := memoPlain)
    (root := root) (origins := origins) hext
  rw [hrw] at hrwSpec
  dsimp only at hrwSpec
  have hstep : MonotonicExt heap heap' := hrwSpec.1
  have hext' : MonotonicExt cs.σ heap' := hext.trans hstep
  have hrootV : VarsIn cs.σ root (Set.Iio T.size) := hvb root (Array.getElem_mem hk)
  refine ⟨by rw [Array.size_push, hsize], hext', ?_, ?_⟩
  · intro hall
    have hprev : ∀ j < k, ∀ r, cs.eq0s[j]? = some r → [traceStore T, cs.σ | r] = some 0 :=
      fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
    obtain ⟨hb0, hd0, hp0⟩ := hfacts hprev
    have hroot0 : [traceStore T, cs.σ | root] = some 0 :=
      hall k (Nat.lt_succ_self k) root (Array.getElem?_eq_getElem hk)
    have hmp : MemoSound cs.σ T memoPlain :=
      evalTopoPoly4_sound topo hb0 (fun h ↦ nomatch h)
    cases hmf : memoPlain[root]? with
    | none =>
      exact ⟨hb0, hd0, fun _ h ↦ nomatch h⟩
    | some f =>
      obtain ⟨hfv, hfe⟩ := hmp root f hmf hrootV
      have hf0 : Opt.Poly4.eval (fullWires T) f = 0 := hfe 0 hroot0
      set bools1 := match Opt.Inline.bitWireOf? f with
        | some b => Opt.Inline.markBool bools b
        | none => bools
      have hb1 : BoolsSound T bools1 := bitWireOf?_sound hb0 hf0
      set bools2 := match prevPoly with
        | some fPrev =>
          match Opt.Inline.matchIsZeroPair? fPrev f with
          | some (o, _, _, _, _) => Opt.Inline.markBool bools1 o
          | none => bools1
        | none => bools1
      have hb2 : BoolsSound T bools2 := by
        dsimp only [bools2]
        cases hpp : prevPoly with
        | none => exact hb1
        | some fPrev =>
          cases hiz : Opt.Inline.matchIsZeroPair? fPrev f with
          | none => simp only [hiz]; exact hb1
          | some res =>
            simp only [hiz]
            obtain ⟨o, A, E, k1, k2⟩ := res
            exact markBool_sound hb1 (matchIsZeroPair?_sound (hp0 fPrev hpp) hf0 hiz)
      cases hdef : Opt.Inline.extractDef? f with
      | none =>
        simp only [hdef]
        refine ⟨hb2, hd0, fun f' hf' ↦ ?_⟩
        obtain rfl := Option.some.inj hf'
        exact hf0
      | some yP =>
        obtain ⟨y, P⟩ := yP
        simp only [hdef]
        obtain ⟨hy, hPv, hwy, k1, hk1, heq1⟩ := extractDef?_sound hfv hf0 hdef
        refine ⟨?_, ?_, fun f' hf' ↦ ?_⟩
        · change BoolsSound T (if (Opt.Poly4.reduceBool (fun b ↦ bools2[b]?.getD false)
              (Opt.Poly4.sub (Opt.Poly4.mulRaw P P) P)).isEmpty = true then
              Opt.Inline.markBool bools2 y else bools2)
          by_cases hidem : (Opt.Poly4.reduceBool (fun b ↦ bools2[b]?.getD false)
              (Opt.Poly4.sub (Opt.Poly4.mulRaw P P) P)).isEmpty = true
          · rw [if_pos hidem]
            exact markBool_sound hb2 (derived_bool hb2 hy hk1 heq1 hidem hf0)
          · rw [if_neg hidem]
            exact hb2
        · by_cases hcont : defs.contains y = true
          · rw [if_pos hcont]
            exact hd0
          · rw [if_neg hcont]
            intro y' P' hget
            rw [Std.HashMap.getElem?_insert] at hget
            split at hget
            · rename_i heqy
              have hyy : y = y' := beq_iff_eq.mp heqy
              subst hyy
              obtain rfl := Option.some.inj hget
              exact ⟨hPv, hwy⟩
            · exact hd0 y' P' hget
        · obtain rfl := Option.some.inj hf'
          exact hf0
  · intro a ha hprev r r' hcs heq0s'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | haeq
    · have ha' : a < eq0s.size := by omega
      rw [Array.getElem?_push_lt ha', ← Array.getElem?_eq_getElem ha'] at heq0s'
      have hold := heqv a hlt hprev r r' hcs heq0s'
      have hrV : VarsIn cs.σ r (Set.Iio T.size) := hvb r (Array.mem_of_getElem? hcs)
      obtain ⟨val, hve⟩ := eval_isSome_of_varsIn hrV
      have hr'lt : r' < heap.size := lt_of_eval_eq_some (hold.trans hve)
      rw [eval_eq_some_of_wellFormed_of_isPrefixOf hr'lt hstep, hold]
    · subst haeq
      have hcs' : cs.eq0s[a]? = some root := Array.getElem?_eq_getElem hk
      rw [hcs', Option.some.injEq] at hcs
      subst hcs
      rw [← hsize, Array.getElem?_push_size, Option.some.injEq] at heq0s'
      subst heq0s'
      obtain ⟨hb0, hd0, _⟩ := hfacts hprev
      have hmp : MemoSound cs.σ T memoPlain :=
        evalTopoPoly4_sound topo hb0 (fun h ↦ nomatch h)
      exact (hrwSpec.2 hb0 hd0 hmp hrootV).2

/-- Pre-lowering `inline` preserves constraint system satisfaction on traces covering its slots. -/
theorem inlineCs_sat [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : (Opt.Inline.runCs cs).1.Sat T ↔ cs.Sat T := by
  unfold Opt.Inline.runCs
  dsimp only
  split_ifs
  · have hloop := Opt.foldIdx_induction
      (as := cs.eq0s)
      (init := (⟨.emptyWithCapacity cs.eq0s.size, cs.σ, #[], #[], {}, none⟩ : Opt.Inline.CsState p))
      (f := fun st root _ ↦ Opt.Inline.stepAssertion cs.σ st root)
      (P := fun k st ↦ CsInv cs T k st)
      ⟨rfl, MonotonicExt.refl cs.σ,
        fun _ ↦ ⟨fun b hb ↦ by simp at hb, fun _ _ hget ↦ by simp at hget, fun _ h ↦ nomatch h⟩,
        fun a ha ↦ absurd ha (Nat.not_lt_zero a)⟩
      fun i hi st hst ↦ stepAssertion_inv h hi hst
    set st := Opt.foldIdx cs.eq0s
      (⟨.emptyWithCapacity cs.eq0s.size, cs.σ, #[], #[], {}, none⟩ : Opt.Inline.CsState p)
      fun st root _ ↦ Opt.Inline.stepAssertion cs.σ st root
    have hsz : st.eq0s.size = cs.eq0s.size := hloop.size
    have hsat' : (⟨st.eq0s, st.heap⟩ : ConstraintSystem p).Sat T ↔
        ∀ a < cs.eq0s.size, ∀ r', st.eq0s[a]? = some r' → [traceStore T, st.heap | r'] = some 0 := by
      unfold ConstraintSystem.Sat
      constructor
      · intro hs a _ r' hr'
        exact hs r' (Array.mem_of_getElem? hr')
      · intro hs r' hr'
        obtain ⟨a, ha⟩ := Array.mem_iff_getElem?.mp hr'
        have halt : a < cs.eq0s.size := by
          have h1 := (Array.getElem?_eq_some_iff.mp ha).1
          exact hsz ▸ h1
        exact hs a halt r' ha
    have hsat : cs.Sat T ↔
        ∀ a < cs.eq0s.size, ∀ r, cs.eq0s[a]? = some r → [traceStore T, cs.σ | r] = some 0 := by
      unfold ConstraintSystem.Sat
      constructor
      · intro hs a _ r hr
        exact hs r (Array.mem_of_getElem? hr)
      · intro hs r hr
        obtain ⟨a, ha⟩ := Array.mem_iff_getElem?.mp hr
        exact hs a (Array.getElem?_eq_some_iff.mp ha).1 r ha
    rw [hsat', hsat]
    refine forall_iff_of_prefix fun a ha hprev ↦ ?_
    have hcs : cs.eq0s[a]? = some cs.eq0s[a] := Array.getElem?_eq_getElem ha
    have ha' : a < st.eq0s.size := by rw [hsz]; exact ha
    have hst' : st.eq0s[a]? = some st.eq0s[a] := Array.getElem?_eq_getElem ha'
    have heq := hloop.eqv a ha hprev cs.eq0s[a] st.eq0s[a] hcs hst'
    constructor
    · intro h' r hr
      rw [hcs, Option.some.injEq] at hr
      subst hr
      rw [← heq]
      exact h' _ hst'
    · intro h0 r' hr'
      rw [hst', Option.some.injEq] at hr'
      subst hr'
      rw [heq]
      exact h0 _ hcs
  · exact Iff.rfl

/-- Pre-lowering `inline` is sound on traces covering the input variables. -/
theorem inlineCs_sound [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : (Opt.Inline.runCs cs).1.Sat T → cs.Sat T :=
  (inlineCs_sat h).mp

/-- Pre-lowering `inline` is complete on traces covering the input variables. -/
theorem inlineCs_complete [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : cs.Sat T → (Opt.Inline.runCs cs).1.Sat T :=
  (inlineCs_sat h).mpr

end Clap.SoundComplete
