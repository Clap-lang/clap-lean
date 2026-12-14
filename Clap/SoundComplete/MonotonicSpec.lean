import Clap.SoundComplete.Gates.Basic

/-! Specs of `HashConsM` runs, which only extend the heap. -/

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ}

/-! ### Values of refs in a growing heap -/

theorem MonotonicExt.refl (σ : HashConsSt p) : MonotonicExt σ σ := by
  simp [MonotonicExt]

theorem MonotonicExt.trans {σ₁ σ₂ σ₃ : HashConsSt p} (h₁ : MonotonicExt σ₁ σ₂)
    (h₂ : MonotonicExt σ₂ σ₃) : MonotonicExt σ₁ σ₃ :=
  Array.isPrefixOf_trans h₁ h₂

theorem MonotonicExt.lt_size {σ σ' : HashConsSt p} {r : ExprRef} (hx : MonotonicExt σ σ')
    (h : r < σ.size) : r < σ'.size :=
  lt_of_lt_of_le h (HashConsSt.size_le_size_of_prefixOf hx)

theorem HasVal.mono {Γ : VarStore p} {σ σ' : HashConsSt p} {e : ExprRef} {v : Option (ZMod p)}
    (h : HasVal Γ σ e v) (hx : MonotonicExt σ σ') : HasVal Γ σ' e v :=
  ⟨hx.lt_size h.1, by rw [eval_eq_some_of_wellFormed_of_isPrefixOf h.1 hx]; exact h.2⟩

/-- From `σ`, `m` ends in an extension of `σ` where its result satisfies `Q`. -/
def MonotonicSpec {α : Type} (m : HashConsM p α) (σ : HashConsSt p)
    (Q : HashConsSt p → α → Prop) : Prop :=
  MonotonicExt σ (m.run σ).2 ∧ Q (m.run σ).2 (m.run σ).1

section Specs

variable {α β : Type} {Γ : VarStore p}

theorem MonotonicSpec.pure {a : α} {σ : HashConsSt p} {Q : HashConsSt p → α → Prop} (h : Q σ a) :
    MonotonicSpec (pure a) σ Q :=
  ⟨MonotonicExt.refl σ, h⟩

theorem MonotonicSpec.bind {m : HashConsM p α} {f : α → HashConsM p β} {σ : HashConsSt p}
    {Q : HashConsSt p → α → Prop} {R : HashConsSt p → β → Prop} (h : MonotonicSpec m σ Q)
    (hf : ∀ σ' a, MonotonicExt σ σ' → Q σ' a → MonotonicSpec (f a) σ' R) :
    MonotonicSpec (m >>= f) σ R := by
  obtain ⟨hx, hq⟩ := h
  obtain ⟨hx', hr⟩ := hf _ _ hx hq
  exact ⟨hx.trans hx', hr⟩

theorem MonotonicSpec.map {m : HashConsM p α} {g : α → β} {σ : HashConsSt p}
    {R : HashConsSt p → β → Prop} (h : MonotonicSpec m σ fun σ' a ↦ R σ' (g a)) :
    MonotonicSpec (g <$> m) σ R :=
  h

theorem MonotonicSpec.imp {m : HashConsM p α} {σ : HashConsSt p} {Q R : HashConsSt p → α → Prop}
    (h : MonotonicSpec m σ Q) (hQR : ∀ σ' a, MonotonicExt σ σ' → Q σ' a → R σ' a) :
    MonotonicSpec m σ R :=
  ⟨h.1, hQR _ _ h.1 h.2⟩

/-- A spec and a run of the action give the heap extension and the postcondition. -/
theorem MonotonicSpec.of_run {m : HashConsM p α} {σ σ' : HashConsSt p} {a : α}
    {Q : HashConsSt p → α → Prop} (h : MonotonicSpec m σ Q) (hrun : m.run σ = (a, σ')) :
    MonotonicExt σ σ' ∧ Q σ' a := by
  rw [MonotonicSpec, hrun] at h
  exact h

/-- An action that extends the heap meets the trivial postcondition. -/
theorem MonotonicSpec.of_wellFormed {m : HashConsM p α} {σ : HashConsSt p} (h : m.wellFormed σ) :
    MonotonicSpec m σ fun _ _ ↦ True :=
  ⟨isPrefixOf_of_wellFormed h, trivial⟩

/-- `P` survives heap growth. -/
def Monotonic (P : HashConsSt p → Prop) : Prop := ∀ σ σ', MonotonicExt σ σ' → P σ → P σ'

/-- A `mapM` whose steps meet a stable postcondition meets it for every element. -/
theorem MonotonicSpec.mapM {f : α → HashConsM p β} {P : HashConsSt p → α → Prop}
    {R : HashConsSt p → β → α → Prop} (hP : ∀ x, Monotonic (P · x))
    (hR : ∀ r x, Monotonic (R · r x))
    (hf : ∀ x σ, P σ x → MonotonicSpec (f x) σ fun σ' r ↦ R σ' r x) :
    ∀ (l : List α) (σ : HashConsSt p), (∀ x ∈ l, P σ x) →
      MonotonicSpec (l.mapM f) σ fun σ' rs ↦ List.Forall₂ (R σ') rs l
  | [], _, _ => .pure .nil
  | x :: xs, σ, hl => by
    rw [List.mapM_cons]
    refine (hf x σ (hl x (.head _))).bind fun σ₁ r hx₁ hr ↦ ?_
    refine (MonotonicSpec.mapM hP hR hf xs σ₁ fun y hy ↦ hP y _ _ hx₁ (hl y (.tail _ hy))).bind
      fun σ₂ rs hx₂ hrs ↦ ?_
    exact .pure (.cons (hR r x _ _ hx₂ hr) hrs)

/-- A spec of the `mapM` of a vector's list is a spec of the vector's `mapM`. -/
theorem MonotonicSpec.vector_mapM {n : ℕ} {f : α → HashConsM p β} {v : Vector α n}
    {σ : HashConsSt p} {Q : HashConsSt p → List β → Prop}
    (h : MonotonicSpec (v.toList.mapM f) σ Q) :
    MonotonicSpec (v.mapM f) σ fun σ' rs ↦ Q σ' rs.toList := by
  have e : Vector.toArray <$> v.mapM f = List.toArray <$> v.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.mapM_eq_mapM_toList]
    rfl
  have e' : (Vector.toArray ((v.mapM f).run σ).1, ((v.mapM f).run σ).2) =
      (List.toArray ((v.toList.mapM f).run σ).1, ((v.toList.mapM f).run σ).2) :=
    congrArg (fun m : HashConsM p (Array β) ↦ m.run σ) e
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e'
  have h₃ : ((v.mapM f).run σ).1.toList = ((v.toList.mapM f).run σ).1 := by
    rw [Vector.toList, h₁]
  refine ⟨h₂ ▸ h.1, ?_⟩
  show Q ((v.mapM f).run σ).2 ((v.mapM f).run σ).1.toList
  rw [h₂, h₃]
  exact h.2

/-- A `foldrM` whose steps keep an invariant keeps it, given stable facts about the elements. -/
theorem MonotonicSpec.foldrM {f : α → β → HashConsM p β} {P : HashConsSt p → α → Prop}
    (I : HashConsSt p → List α → β → Prop) (hP : ∀ x, Monotonic (P · x))
    (hf : ∀ x xs b σ, P σ x → I σ xs b → MonotonicSpec (f x b) σ fun σ' b' ↦ I σ' (x :: xs) b') :
    ∀ (l : List α) (init : β) (σ : HashConsSt p), (∀ x ∈ l, P σ x) → I σ [] init →
      MonotonicSpec (l.foldrM f init) σ fun σ' b ↦ I σ' l b
  | [], _, _, _, hi => .pure hi
  | x :: xs, init, σ, hl, hi => by
    rw [List.foldrM_cons]
    refine (MonotonicSpec.foldrM I hP hf xs init σ (fun y hy ↦ hl y (.tail _ hy)) hi).bind
      fun σ₁ b hx₁ hb ↦ ?_
    exact hf x xs b σ₁ (hP x _ _ hx₁ (hl x (.head _))) hb

/-- A `Vector.ofFnM` whose steps meet a stable postcondition meets it at every index. -/
theorem MonotonicSpec.ofFnM {R : HashConsSt p → α → ℕ → Prop} (hR : ∀ r i, Monotonic (R · r i)) :
    ∀ {n : ℕ} (f : Fin n → HashConsM p α), (∀ i σ, MonotonicSpec (f i) σ fun σ' r ↦ R σ' r i) →
      ∀ σ, MonotonicSpec (Vector.ofFnM f) σ fun σ' v ↦ ∀ i : Fin n, R σ' v[i] i
  | 0, _, _, σ => by
    rw [Vector.ofFnM_zero]
    exact .pure fun i ↦ i.elim0
  | n + 1, f, hf, σ => by
    rw [Vector.ofFnM_succ]
    refine (MonotonicSpec.ofFnM hR (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc) σ).bind
      fun σ₁ as hx₁ has ↦ ?_
    refine (hf (Fin.last n) σ₁).bind fun σ₂ a hx₂ ha ↦ .pure fun i ↦ ?_
    simp only [Fin.getElem_fin, Vector.getElem_push]
    split
    · exact hR _ _ _ _ hx₂ (has ⟨i, ‹_›⟩)
    · obtain rfl : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      exact ha

/-- A `dite` whose branches bind into the same continuation meets what the continuation meets
after either branch. -/
theorem MonotonicSpec.dite_bind {c : Prop} [Decidable c] {m₁ : c → HashConsM p α}
    {m₂ : ¬c → HashConsM p α} {f : α → HashConsM p β} {σ : HashConsSt p}
    {Q : HashConsSt p → α → Prop} {R : HashConsSt p → β → Prop}
    (h₁ : ∀ h, MonotonicSpec (m₁ h) σ Q) (h₂ : ∀ h, MonotonicSpec (m₂ h) σ Q)
    (hf : ∀ σ' a, MonotonicExt σ σ' → Q σ' a → MonotonicSpec (f a) σ' R) :
    MonotonicSpec (if h : c then m₁ h >>= f else m₂ h >>= f) σ R := by
  split
  · exact (h₁ _).bind hf
  · exact (h₂ _).bind hf

/-- Two specs of one action give the spec of their conjunction. -/
theorem MonotonicSpec.and {m : HashConsM p α} {σ : HashConsSt p} {Q R : HashConsSt p → α → Prop}
    (h₁ : MonotonicSpec m σ Q) (h₂ : MonotonicSpec m σ R) :
    MonotonicSpec m σ fun σ' a ↦ Q σ' a ∧ R σ' a :=
  ⟨h₁.1, h₁.2, h₂.2⟩

theorem spec_mkConstant (Γ : VarStore p) (c : ZMod p) (σ : HashConsSt p) :
    MonotonicSpec (mkConstant c) σ fun σ' r ↦ HasVal Γ σ' r (some c) :=
  ⟨isPrefixOf_of_wellFormed wellFormed_mkConstant, getResult_lt_getHashConsState_size_mkConstant,
    eval_mkConstant⟩

theorem spec_mkVar (Γ : VarStore p) (i : ℕ) (σ : HashConsSt p) :
    MonotonicSpec (mkVar i) σ fun σ' r ↦ HasVal Γ σ' r Γ[i]? := by
  refine ⟨isPrefixOf_of_wellFormed wellFormed_mkVar, getResult_lt_getHashConsState_size_mkVar, ?_⟩
  change [Γ|⦃(mkVar i).getResult σ, (mkVar i).getHashConsState σ⦄] = _
  rw [eval_eq_evalRec (e := ⦃(mkVar i).getResult σ, (mkVar i).getHashConsState σ⦄)
    getResult_lt_getHashConsState_size_mkVar]
  exact evalRec_v Expr.deref_mkVar_eq_some

/-- `evalRec` of a binary node applies its operation to the values of its operands. -/
theorem evalRec_binOp {e : Expr p} {l r : ExprRef} {op : BinaryOp}
    (h : *ₑe = some (.binary_op l r op)) :
    Expr.evalRec Γ e =
      (match op with | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)) <$>
        Expr.evalRec Γ ⦃l, e.σ⦄ <*> Expr.evalRec Γ ⦃r, e.σ⦄ := by
  cases op
  · exact evalRec_eq_of_deref_eq_some_add h
  · exact evalRec_eq_of_deref_eq_some_sub h
  · exact evalRec_eq_of_deref_eq_some_mul h

/-- The value of a binary node from its operands' values. -/
theorem eval_binary {σ σ' : HashConsSt p} {a b r : ExprRef} {op : BinaryOp}
    {va vb : Option (ZMod p)} (ha : HasVal Γ σ a va) (hb : HasVal Γ σ b vb) (hx : MonotonicExt σ σ')
    (hr : r < σ'.size) (hd : *ₑ⦃r, σ'⦄ = some (.binary_op a b op)) :
    [Γ, σ'|r] =
      (match op with | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)) <$> va <*> vb := by
  rw [eval_eq_evalRec (e := ⦃r, σ'⦄) hr]
  have ha' := ha.mono hx
  have hb' := hb.mono hx
  rw [← ha'.2, ← hb'.2, eval_eq_evalRec (e := ⦃a, σ'⦄) ha'.1, eval_eq_evalRec (e := ⦃b, σ'⦄) hb'.1]
  exact evalRec_binOp hd

theorem spec_mkAdd {σ : HashConsSt p} {a b : ExprRef} {va vb : Option (ZMod p)}
    (ha : HasVal Γ σ a va) (hb : HasVal Γ σ b vb) :
    MonotonicSpec (mkAdd a b) σ fun σ' r ↦ HasVal Γ σ' r ((· + ·) <$> va <*> vb) := by
  have hx := isPrefixOf_of_wellFormed (wellFormed_mkAdd (l := a) (r := b) (σ := σ))
  have hr := getResult_lt_getHashConsState_size_mkAdd (σ := σ) ha.1 hb.1
  exact ⟨hx, hr, eval_binary ha hb hx hr (Expr.deref_mkAdd_eq_some ha.1 hb.1)⟩

theorem spec_mkSub {σ : HashConsSt p} {a b : ExprRef} {va vb : Option (ZMod p)}
    (ha : HasVal Γ σ a va) (hb : HasVal Γ σ b vb) :
    MonotonicSpec (mkSub a b) σ fun σ' r ↦ HasVal Γ σ' r ((· - ·) <$> va <*> vb) := by
  have hx := isPrefixOf_of_wellFormed (wellFormed_mkSub (l := a) (r := b) (σ := σ))
  have hr := getResult_lt_getHashConsState_size_mkSub (σ := σ) ha.1 hb.1
  exact ⟨hx, hr, eval_binary ha hb hx hr (Expr.deref_mkSub_eq_some ha.1 hb.1)⟩

theorem spec_mkMul {σ : HashConsSt p} {a b : ExprRef} {va vb : Option (ZMod p)}
    (ha : HasVal Γ σ a va) (hb : HasVal Γ σ b vb) :
    MonotonicSpec (mkMul a b) σ fun σ' r ↦ HasVal Γ σ' r ((· * ·) <$> va <*> vb) := by
  have hx := isPrefixOf_of_wellFormed (wellFormed_mkMul (l := a) (r := b) (σ := σ))
  have hr := getResult_lt_getHashConsState_size_mkMul (σ := σ) ha.1 hb.1
  exact ⟨hx, hr, eval_binary ha hb hx hr (Expr.deref_mkMul_eq_some ha.1 hb.1)⟩

end Specs

/-! ### Variables of refs in a growing heap -/

/-- `r` is a ref of `σ` that reads only variables in `S`. -/
def VarsIn (σ : HashConsSt p) (r : ExprRef) (S : Set ℕ) : Prop :=
  r < σ.size ∧ ⦃r, σ⦄.varSet ⊆ S

section VarsIn

variable {S : Set ℕ}

/-- A ref keeps its variables in an extension of the heap. -/
theorem VarsIn.mono {σ σ' : HashConsSt p} {r : ExprRef} (h : VarsIn σ r S)
    (hx : MonotonicExt σ σ') : VarsIn σ' r S :=
  ⟨hx.lt_size h.1, by rw [varSet.varSet_mk_eq_of_prefix h.1 hx]; exact h.2⟩

/-- A ref that reads only variables of `S` reads only variables of a larger set. -/
theorem VarsIn.subset {σ : HashConsSt p} {r : ExprRef} {T : Set ℕ} (h : VarsIn σ r S)
    (hST : S ⊆ T) : VarsIn σ r T :=
  ⟨h.1, h.2.trans hST⟩

/-- A constant reads no variable. -/
theorem spec_mkConstant_vars (c : ZMod p) (σ : HashConsSt p) :
    MonotonicSpec (mkConstant c) σ fun σ' r ↦ VarsIn σ' r S := by
  refine ⟨isPrefixOf_of_wellFormed wellFormed_mkConstant,
    getResult_lt_getHashConsState_size_mkConstant, ?_⟩
  change ⦃(mkConstant c).getResult σ, (mkConstant c).getHashConsState σ⦄.varSet ⊆ S
  rw [varSet.varSet_mkConstant]
  exact Set.empty_subset S

/-- A variable node reads its variable. -/
theorem spec_mkVar_vars {i : ℕ} (hi : i ∈ S) (σ : HashConsSt p) :
    MonotonicSpec (mkVar i) σ fun σ' r ↦ VarsIn σ' r S := by
  refine ⟨isPrefixOf_of_wellFormed wellFormed_mkVar, getResult_lt_getHashConsState_size_mkVar, ?_⟩
  change ⦃(mkVar i).getResult σ, (mkVar i).getHashConsState σ⦄.varSet ⊆ S
  rw [varSet.varSet_mkVar]
  exact Set.singleton_subset_iff.mpr hi

/-- A sum reads the variables of its operands. -/
theorem spec_mkAdd_vars {σ : HashConsSt p} {a b : ExprRef} (ha : VarsIn σ a S)
    (hb : VarsIn σ b S) : MonotonicSpec (mkAdd a b) σ fun σ' r ↦ VarsIn σ' r S := by
  refine ⟨isPrefixOf_of_wellFormed (wellFormed_mkAdd (l := a) (r := b) (σ := σ)),
    getResult_lt_getHashConsState_size_mkAdd ha.1 hb.1, ?_⟩
  change ⦃(mkAdd a b).getResult σ, (mkAdd a b).getHashConsState σ⦄.varSet ⊆ S
  rw [varSet.varSet_mkAdd ha.1 hb.1]
  exact Set.union_subset ha.2 hb.2

/-- A difference reads the variables of its operands. -/
theorem spec_mkSub_vars {σ : HashConsSt p} {a b : ExprRef} (ha : VarsIn σ a S)
    (hb : VarsIn σ b S) : MonotonicSpec (mkSub a b) σ fun σ' r ↦ VarsIn σ' r S := by
  refine ⟨isPrefixOf_of_wellFormed (wellFormed_mkSub (l := a) (r := b) (σ := σ)),
    getResult_lt_getHashConsState_size_mkSub ha.1 hb.1, ?_⟩
  change ⦃(mkSub a b).getResult σ, (mkSub a b).getHashConsState σ⦄.varSet ⊆ S
  rw [varSet.varSet_mkSub ha.1 hb.1]
  exact Set.union_subset ha.2 hb.2

/-- A product reads the variables of its operands. -/
theorem spec_mkMul_vars {σ : HashConsSt p} {a b : ExprRef} (ha : VarsIn σ a S)
    (hb : VarsIn σ b S) : MonotonicSpec (mkMul a b) σ fun σ' r ↦ VarsIn σ' r S := by
  refine ⟨isPrefixOf_of_wellFormed (wellFormed_mkMul (l := a) (r := b) (σ := σ)),
    getResult_lt_getHashConsState_size_mkMul ha.1 hb.1, ?_⟩
  change ⦃(mkMul a b).getResult σ, (mkMul a b).getHashConsState σ⦄.varSet ⊆ S
  rw [varSet.varSet_mkMul ha.1 hb.1]
  exact Set.union_subset ha.2 hb.2

end VarsIn

/-! ### Moving facts to a later heap -/

/-- Closes `MonotonicExt σ σ'` by walking the steps in the context from `σ`. -/
macro "heap_chain" : tactic => `(tactic|
  repeat' (first
    | with_reducible assumption
    | refine MonotonicExt.trans (by with_reducible assumption) ?_))

/-- Moves a fact about a ref from an older heap to the goal's heap. -/
macro "heap_mono" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine HasVal.mono (by with_reducible assumption) ?_; heap_chain)
  | (refine VarsIn.mono (by with_reducible assumption) ?_; heap_chain)
  | (refine MonotonicExt.lt_size ?_ (by with_reducible assumption); heap_chain))

end Clap.SoundComplete
