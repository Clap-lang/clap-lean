import Clap.Model.CircuitEvalSt
import Clap.Model.WitnessGenerator.toWg

namespace Clap.SoundComplete

open HashConsM ConstraintSystem
open WitnessGenerator (fpMulUnsafe)

variable {p : ℕ}

/-! ### Values in a growing heap -/

/-- `σ'` extends `σ` by appending nodes. -/
def MonotonicExt (σ σ' : HashConsSt p) : Prop := σ.exprs.isPrefixOf σ'.exprs = true

/-- `e` is a ref of `σ` with value `v` under `Γ`. -/
def HasVal (Γ : VarStore p) (σ : HashConsSt p) (e : ExprRef) (v : Option (ZMod p)) : Prop :=
  e < σ.size ∧ [Γ, σ|e] = v

/-! ### One cache for every ref -/

section Cache

variable {Γ : VarStore p}

/-- The cache never grows past the heap. -/
theorem size_evalWithCache_le {cache : ValueCache p} {e : Expr p} (h : cache.size ≤ e.σ.size) :
    (Expr.evalWithCache Γ cache e).size ≤ e.σ.size := by
  fun_induction Expr.evalWithCache Γ cache e with
  | case1 => exact h
  | case2 => exact h
  | case3 cache _ expr hsome _ ih =>
    apply ih
    have : cache.size < e.σ.size := by
      have := Array.getElem?_eq_some_iff.mp hsome
      simpa [HashConsSt.size] using this.1
    simp only [Array.size_push]
    omega

/-- A cache whose entries are values keeps them as it grows. -/
theorem getElem_evalWithCache {cache : ValueCache p} {e : Expr p}
    (h : ∀ r (hr : r < cache.size), cache[r] = Expr.evalRec Γ ⦃r, e.σ⦄) :
    ∀ r (hr : r < (Expr.evalWithCache Γ cache e).size),
      (Expr.evalWithCache Γ cache e)[r] = Expr.evalRec Γ ⦃r, e.σ⦄ := by
  fun_induction Expr.evalWithCache Γ cache e with
  | case1 => exact h
  | case2 => exact h
  | case3 cache _ expr hsome _ ih =>
    apply ih
    intro r hr
    rw [Array.size_push] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [Array.getElem_push_lt hr]
      exact h r hr
    · rw [Array.getElem_push_eq]
      exact evalCore_evalRec (e := ⦃cache.size, e.σ⦄) hsome fun ref href ↦ by
        rw [getElem!_pos cache ref href]
        exact h ref href

/-- A ref past the heap has no value. -/
theorem eval_eq_none_of_le {σ : HashConsSt p} {r : ExprRef} (h : σ.size ≤ r) : [Γ, σ|r] = none := by
  have hs := size_evalWithCache_le (Γ := Γ) (cache := #[]) (e := ⦃r, σ⦄) (by simp)
  unfold eval
  rw [getElem!_neg _ _ (by simp at hs ⊢; omega)]
  rfl

theorem lt_of_eval_eq_some {σ : HashConsSt p} {r : ExprRef} {v : ZMod p} (h : [Γ, σ|r] = some v) :
    r < σ.size := by
  by_contra hc
  rw [eval_eq_none_of_le (not_lt.mp hc)] at h
  cases h

/-- One cache over the whole heap holds the value of every ref. -/
theorem getElem?_evalWithCache_last {σ : HashConsSt p} (hσ : 0 < σ.size) (r : ExprRef) :
    (Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄)[r]? =
      if r < σ.size then some [Γ, σ|r] else none := by
  have hle : (Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄).size ≤ σ.size :=
    size_evalWithCache_le (cache := #[]) (e := ⦃σ.size - 1, σ⦄) (Nat.zero_le _)
  have hge : σ.size - 1 < (Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄).size :=
    lt_size_evalWithCache_of_lt_size (e := ⦃σ.size - 1, σ⦄) (show σ.size - 1 < σ.size by omega)
  have hsize : (Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄).size = σ.size := by omega
  by_cases hr : r < σ.size
  · rw [if_pos hr]
    have hc := getElem_evalWithCache (Γ := Γ) (cache := #[]) (e := ⦃σ.size - 1, σ⦄)
      (fun r hr ↦ absurd hr (Nat.not_lt_zero r)) r (lt_of_lt_of_eq hr hsize.symm)
    rw [Array.getElem?_eq_getElem (lt_of_lt_of_eq hr hsize.symm), hc]
    exact congrArg some (eval_eq_evalRec (e := ⦃r, σ⦄) hr).symm
  · rw [if_neg hr]
    exact Array.getElem?_eq_none (by rw [hsize]; exact Nat.le_of_not_lt hr)

end Cache

/-- Every row has value zero. -/
def RowsHold (Γ : VarStore p) (σ : HashConsSt p) (rows : Array ExprRef) : Prop :=
  ∀ c ∈ rows, [Γ, σ|c] = some 0

/-- The slots from `s` hold `vs`. -/
def SlotsHold (Γ : VarStore p) (s : ℕ) (vs : Array (ZMod p)) : Prop :=
  ∀ j (h : j < vs.size), Γ[s + j]? = some vs[j]

/-- Each operand of `g` is a ref of `σ` with value `val`. -/
def OperandsEval (Γ : VarStore p) (σ : HashConsSt p) (g : Gate) (val : ExprRef → ZMod p) : Prop :=
  ∀ e ∈ WitnessGenerator.gateArgs g, HasVal Γ σ e (some (val e))

theorem rowsHold_append {Γ : VarStore p} {σ : HashConsSt p} {rows rows' : Array ExprRef} :
    RowsHold Γ σ (rows ++ rows') ↔ RowsHold Γ σ rows ∧ RowsHold Γ σ rows' := by
  simp only [RowsHold, Array.mem_append, or_imp, forall_and]

theorem RowsHold.mono {Γ : VarStore p} {σ σ' : HashConsSt p} {rows : Array ExprRef}
    (h : RowsHold Γ σ rows) (hx : MonotonicExt σ σ') : RowsHold Γ σ' rows := fun c hc ↦ by
  have hc' := h c hc
  rw [eval_eq_some_of_wellFormed_of_isPrefixOf (lt_of_eval_eq_some hc') hx]
  exact hc'

theorem slotsHold_append {Γ : VarStore p} {s : ℕ} {vs vs' : Array (ZMod p)} :
    SlotsHold Γ s (vs ++ vs') ↔ SlotsHold Γ s vs ∧ SlotsHold Γ (s + vs.size) vs' := by
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := h j (by simp; omega)
      rwa [Array.getElem_append_left hj] at this
    · have := h (vs.size + j) (by simp; omega)
      rw [Array.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h, h'⟩ j hj
    by_cases hj' : j < vs.size
    · rw [Array.getElem_append_left hj']
      exact h j hj'
    · rw [Array.getElem_append_right (by omega)]
      have := h' (j - vs.size) (by simp at hj; omega)
      rwa [show s + vs.size + (j - vs.size) = s + j by omega] at this

/-- The number that limbs of `w` bits stand for. -/
abbrev limbsVal (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : ℕ :=
  ∑ i : Fin k, v[i].val * (2 ^ w) ^ i.val

/-- What fpmul's step asserts on the values of its limbs. -/
def FpmulHolds (w k : ℕ) (av bv pv : Vector (ZMod p) k) : Prop :=
  (∀ x ∈ av, x.val < 2 ^ w) ∧ (∀ x ∈ bv, x.val < 2 ^ w) ∧ (∀ x ∈ pv, x.val < 2 ^ w) ∧
    0 < limbsVal w pv ∧ limbsVal w av * limbsVal w bv < limbsVal w pv * (2 ^ w) ^ k ∧
    2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p

/-- What the step of `g` asserts besides allocatedness, on the values of its operands. -/
def stepConstraint : Gate → (ExprRef → ZMod p) → Prop
  | .eq0 e, val => val e = 0
  | .share _, _ => True
  | .isZero _, _ => True
  | .num2bits w e, val => (val e).val < 2 ^ w ∧ 2 ^ w ≤ p
  | .fpmul w k a b p', val => FpmulHolds w k (a.map val) (b.map val) (p'.map val)

/-- The values the step of `g` allocates. -/
def stepOutputs : (g : Gate) → (ExprRef → ZMod p) → Vector (ZMod p) g.numAllocStep
  | .eq0 _, _ => #v[]
  | .share e, val => #v[val e]
  | .isZero e, val => #v[if val e = 0 then 1 else 0]
  | .num2bits w e, val => num2bitsLsbPureV w (val e)
  | .fpmul w k a b p', val => EvalSt.fpMulPureV w k (a.map val) (b.map val) (p'.map val)

/-- The step's constraint holds and its outputs sit at the gate's output slots. -/
def StepHolds (Γ : VarStore p) (s : ℕ) (g : Gate) (val : ExprRef → ZMod p) : Prop :=
  stepConstraint g val ∧ ∀ t (ht : t < g.numAllocStep),
    Γ[s + outputOffset g + t]? = some (stepOutputs g val)[t]

/-- The step's constraint reads `val` only at the operands. -/
theorem stepConstraint_congr {g : Gate} {val val' : ExprRef → ZMod p}
    (h : ∀ e ∈ WitnessGenerator.gateArgs g, val e = val' e) :
    stepConstraint g val = stepConstraint g val' := by
  cases g with
  | eq0 e => simp only [stepConstraint, h e (by simp [WitnessGenerator.gateArgs])]
  | share e => rfl
  | isZero e => rfl
  | num2bits w e => simp only [stepConstraint, h e (by simp [WitnessGenerator.gateArgs])]
  | fpmul w k a b p' =>
    have hm : ∀ v : Vector ExprRef k, (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs
        (.fpmul w k a b p')) → v.map val = v.map val' := fun v hv ↦
      Vector.map_congr_left fun e he ↦ h e (hv e he)
    simp only [stepConstraint, hm a fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hm b fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hm p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]]

/-- The step's outputs read `val` only at the operands. -/
theorem stepOutputs_congr {g : Gate} {val val' : ExprRef → ZMod p}
    (h : ∀ e ∈ WitnessGenerator.gateArgs g, val e = val' e) :
    stepOutputs g val = stepOutputs g val' := by
  cases g with
  | eq0 e => rfl
  | share e => simp only [stepOutputs, h e (by simp [WitnessGenerator.gateArgs])]
  | isZero e => simp only [stepOutputs, h e (by simp [WitnessGenerator.gateArgs])]
  | num2bits w e => simp only [stepOutputs, h e (by simp [WitnessGenerator.gateArgs])]
  | fpmul w k a b p' =>
    have hm : ∀ v : Vector ExprRef k, (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs
        (.fpmul w k a b p')) → v.map val = v.map val' := fun v hv ↦
      Vector.map_congr_left fun e he ↦ h e (hv e he)
    simp only [stepOutputs, hm a fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hm b fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hm p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]]

/-- The end of the nodes `runStep` fills for `g`. -/
def argsEnd (g : Gate) : ℕ :=
  match (WitnessGenerator.gateArgs g).max? with
  | some m => m + 1
  | none => 0

/-- The cache that holds `val e` at each ref `e` below `n`. -/
def valCache (val : ExprRef → ZMod p) (n : ℕ) : ValueCache p :=
  Array.ofFn fun e : Fin n ↦ some (val e)

/-- The witness of `g` when its operands have values `val`, as the witness generator writes it. -/
def gateWitness [Fact p.Prime] (g : Gate) (val : ExprRef → ZMod p) : Array (ZMod p) :=
  WitnessGenerator.gateWitness (valCache val (argsEnd g)) #[] g

/-- If the operands have values `val` and the rows hold then the step holds. -/
def GateSound (Γ : VarStore p) (σ σ' : HashConsSt p) (s : ℕ) (g : Gate) (val : ExprRef → ZMod p)
    (rows : Array ExprRef) : Prop :=
  OperandsEval Γ σ g val → RowsHold Γ σ' rows → StepHolds Γ s g val

/-- If the operands have values `val`, the step's constraint holds and the gate's slots hold its
witness then the rows hold. -/
def GateComplete [Fact p.Prime] (Γ : VarStore p) (σ σ' : HashConsSt p) (s : ℕ) (g : Gate)
    (val : ExprRef → ZMod p) (rows : Array ExprRef) : Prop :=
  OperandsEval Γ σ g val → stepConstraint g val → SlotsHold Γ s (gateWitness g val) → RowsHold Γ σ' rows

theorem alloc_nil {st : EvalSt p} : st.alloc (#v[] : Vector (ZMod p) 0) = st := by
  refine EvalSt.ext (by simp) ?_ rfl
  rw [EvalSt.varStore_alloc]
  have : ((Vector.range 0).map (· + st.numAlloc)).zip (#v[] : Vector (ZMod p) 0) = #v[] :=
    Vector.ext fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  rw [this]
  grind

/-- With these operand values, the step of `g` adds `stepConstraint` and allocates `stepOutputs`. -/
theorem step_eq {st : EvalSt p} {σ : HashConsSt p} {g : Gate} {val : ExprRef → ZMod p}
    (hv : ∀ e ∈ WitnessGenerator.gateArgs g, [st.varStore, σ|e] = some (val e)) :
    st.step g σ = (st.addConstraint (stepConstraint g val)).alloc (stepOutputs g val) := by
  have hget : ∀ e ∈ WitnessGenerator.gateArgs g, st[Expr.mk e σ]? = some (val e) := hv
  have hmem : ∀ e ∈ WitnessGenerator.gateArgs g, Expr.mk e σ ∈ st := fun e he ↦ by
    show ([st.varStore, σ|e]).isSome
    rw [hv e he]
    rfl
  cases g with
  | eq0 e =>
    have h := hget e (by simp [WitnessGenerator.gateArgs])
    show st.addConstraint (st[Expr.mk e σ]? = some 0) = (st.addConstraint (val e = 0)).alloc #v[]
    rw [alloc_nil, h, Option.some_inj]
  | share e =>
    have h := hget e (by simp [WitnessGenerator.gateArgs])
    have hm := hmem e (by simp [WitnessGenerator.gateArgs])
    show (st.assertAllocated #v[⟨e, σ⟩]).alloc #v[(st[Expr.mk e σ]?).getD 0] =
      (st.addConstraint True).alloc #v[val e]
    rw [h, EvalSt.assertAllocated_eq_addConstraint]
    congr 2
    exact propext ⟨fun _ ↦ trivial, fun _ x hx ↦ by simp at hx; subst hx; exact hm⟩
  | isZero e =>
    have h := hget e (by simp [WitnessGenerator.gateArgs])
    have hm := hmem e (by simp [WitnessGenerator.gateArgs])
    show (st.assertAllocated #v[⟨e, σ⟩]).alloc #v[if st[Expr.mk e σ]? = some 0 then 1 else 0] =
      (st.addConstraint True).alloc #v[if val e = 0 then 1 else 0]
    rw [h, EvalSt.assertAllocated_eq_addConstraint]
    simp only [Option.some_inj]
    congr 2
    exact propext ⟨fun _ ↦ trivial, fun _ x hx ↦ by simp at hx; subst hx; exact hm⟩
  | num2bits w e =>
    have h := hget e (by simp [WitnessGenerator.gateArgs])
    have hm := hmem e (by simp [WitnessGenerator.gateArgs])
    show (((st.assertAllocated #v[⟨e, σ⟩]).addConstraint
      (((st[Expr.mk e σ]?).getD 0).val < 2 ^ w)).addConstraint
      (2 ^ w ≤ p)).alloc (num2bitsLsbPureV w ((st[Expr.mk e σ]?).getD 0)) =
      (st.addConstraint ((val e).val < 2 ^ w ∧ 2 ^ w ≤ p)).alloc (num2bitsLsbPureV w (val e))
    rw [h]
    congr 1
    refine EvalSt.ext rfl rfl (propext ?_)
    simp only [EvalSt.constraints_addConstraint, EvalSt.constraints_assertAllocated,
      Option.getD_some]
    constructor
    · rintro ⟨⟨⟨hc, _⟩, h1⟩, h2⟩
      exact ⟨hc, h1, h2⟩
    · rintro ⟨hc, h1, h2⟩
      exact ⟨⟨⟨hc, fun x hx ↦ by simp at hx; subst hx; exact hm⟩, h1⟩, h2⟩
  | fpmul w k a b p' =>
    obtain ⟨n, Γ, C⟩ := st
    have hmap : ∀ v : Vector ExprRef k, (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs
        (.fpmul w k a b p')) → v.map (fun e ↦ ([Γ, σ|e]).getD 0) = v.map val := fun v hvv ↦
      Vector.map_congr_left fun e he ↦ by
        show ([Γ, σ|e]).getD 0 = val e
        rw [show [Γ, σ|e] = some (val e) from hv e (hvv e he)]
        rfl
    rw [EvalSt.step_fpmul, EvalSt.stepFpmul_mk]
    simp only [hmap a fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hmap b fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hmap p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]]
    refine EvalSt.ext rfl rfl (propext ?_)
    simp only [EvalSt.constraints_alloc, EvalSt.constraints_addConstraint, stepConstraint,
      FpmulHolds]
    constructor
    · rintro ⟨hc, _, h⟩
      exact ⟨hc, h⟩
    · rintro ⟨hc, h⟩
      refine ⟨hc, fun e he ↦ ?_, h⟩
      have := hmem e (by simpa [WitnessGenerator.gateArgs, or_assoc] using he)
      exact this

/-- The step's constraints are the earlier ones, its operands' allocatedness and
`stepConstraint`. -/
theorem constraints_step_iff {st : EvalSt p} {σ : HashConsSt p} {g : Gate} :
    (st.step g σ).constraints ↔ st.constraints ∧
      (∀ e ∈ WitnessGenerator.gateArgs g, ([st.varStore, σ|e]).isSome) ∧
      stepConstraint g (fun e ↦ ([st.varStore, σ|e]).getD 0) := by
  by_cases hall : ∀ e ∈ WitnessGenerator.gateArgs g, ([st.varStore, σ|e]).isSome
  · have hv : ∀ e ∈ WitnessGenerator.gateArgs g,
        [st.varStore, σ|e] = some (([st.varStore, σ|e]).getD 0) := fun e he ↦ by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hall e he)
      rw [hx]
      rfl
    rw [step_eq hv, EvalSt.constraints_alloc, EvalSt.constraints_addConstraint]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hall, h₂⟩, fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
  · refine iff_of_false (fun h ↦ hall ?_) (fun h ↦ hall h.2.1)
    intro e he
    cases g with
    | eq0 e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      rw [EvalSt.step_eq0, EvalSt.constraints_stepEq0] at h
      show ([st.varStore, σ|e]).isSome
      rw [show [st.varStore, σ|e] = some 0 from h.2]
      rfl
    | share e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      rw [EvalSt.step_share, EvalSt.constraints_stepShare] at h
      exact h.2
    | isZero e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      rw [EvalSt.step_isZero, EvalSt.constraints_stepIsZero] at h
      exact h.2
    | num2bits w e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      rw [EvalSt.step_num2bits, EvalSt.constraints_stepNum2bits] at h
      exact h.2.1
    | fpmul w k a b p' =>
      rw [EvalSt.step_fpmul, EvalSt.constraints_stepFpmul] at h
      exact h.2.1 e (by simpa [WitnessGenerator.gateArgs, or_assoc] using he)

/-! ### Reading the cache -/

/-- A cache entry that holds a value reads as that value. -/
theorem get!_of_getElem? {cache : ValueCache p} {e : ExprRef} {v : ZMod p}
    (h : cache[e]? = some (some v)) : cache[e]!.get! = v := by
  rw [getElem!_def, h]
  rfl

/-- Reading refs that the cache holds gives their values. -/
theorem map_read {k : ℕ} {cache : ValueCache p} {val : ExprRef → ZMod p} {v : Vector ExprRef k}
    (h : ∀ e ∈ v, cache[e]? = some (some (val e))) : v.map (cache[·]!.get!) = v.map val :=
  Vector.ext fun i hi ↦ by
    rw [Vector.getElem_map, Vector.getElem_map]
    exact get!_of_getElem? (h _ (Vector.getElem_mem hi))

theorem getElem?_valCache {val : ExprRef → ZMod p} {n e : ℕ} (h : e < n) :
    (valCache val n)[e]? = some (some (val e)) := by
  simp [valCache, h]

theorem lt_argsEnd {g : Gate} {e : ExprRef} (h : e ∈ WitnessGenerator.gateArgs g) :
    e < argsEnd g := by
  have hle := List.le_max?_getD_of_mem (k := 0) h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem h)
  rw [hm, Option.getD_some] at hle
  simp only [argsEnd, hm]
  exact Nat.lt_succ_of_le hle

/-- The cache of `gateWitness` holds `val` at each operand. -/
theorem getElem?_valCache_argsEnd {g : Gate} {val : ExprRef → ZMod p} {e : ExprRef}
    (h : e ∈ WitnessGenerator.gateArgs g) : (valCache val (argsEnd g))[e]? = some (some (val e)) :=
  getElem?_valCache (lt_argsEnd h)

/-! ### The witnesses as values -/

theorem gateWitness_eq0 [Fact p.Prime] (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.eq0 e) val = #[] :=
  rfl

theorem gateWitness_share [Fact p.Prime] (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.share e) val = #[val e] := by
  rw [gateWitness, WitnessGenerator.gateWitness, WitnessGenerator.share,
    get!_of_getElem? (getElem?_valCache_argsEnd (e := e) (by simp [WitnessGenerator.gateArgs]))]
  rfl

theorem gateWitness_isZero [Fact p.Prime] (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.isZero e) val = #[(val e)⁻¹, if val e = 0 then 1 else 0] := by
  have h := get!_of_getElem? (getElem?_valCache_argsEnd (val := val) (g := .isZero e) (e := e)
    (by simp [WitnessGenerator.gateArgs]))
  simp only [gateWitness, WitnessGenerator.gateWitness, WitnessGenerator.isZeroUnsafe, h,
    beq_iff_eq, Array.empty_append]
  rfl

theorem gateWitness_num2bits [Fact p.Prime] (w : ℕ) (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.num2bits w e) val = (num2bitsLsbPureV w (val e)).toArray := by
  have h := get!_of_getElem? (getElem?_valCache_argsEnd (val := val) (g := .num2bits w e)
    (e := e) (by simp [WitnessGenerator.gateArgs]))
  simp only [gateWitness, WitnessGenerator.gateWitness, WitnessGenerator.num2bitsUnsafe, h,
    Array.empty_append]

/-! ### The fpmul witness -/

/-- A fold that appends to its start value appends to the empty array. -/
theorem foldr_append {α : Type} (f : α → Array (ZMod p)) (tr : Array (ZMod p)) :
    ∀ l : List α, l.foldr (fun x trace ↦ trace ++ f x) tr =
      tr ++ l.foldr (fun x trace ↦ trace ++ f x) #[]
  | [] => by simp
  | x :: l => by rw [List.foldr_cons, List.foldr_cons, foldr_append f tr l, Array.append_assoc]

/-- Appending the bits of values only appends to the trace. -/
theorem bits_append {k : ℕ} (w : ℕ) (vs : Vector (ZMod p) k) (tr X : Array (ZMod p)) :
    vs.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) (tr ++ X) =
      tr ++ vs.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) X := by
  simp only [← Vector.foldr_toList]
  rw [foldr_append _ (tr ++ X), foldr_append _ X, Array.append_assoc]

/-- The range checks of the operands append the bits of their values. -/
theorem rangeCheckVec_eq {k : ℕ} (cache : ValueCache p) (tr : Array (ZMod p)) (w : ℕ)
    (v : Vector ExprRef k) :
    WitnessGenerator.rangeCheckVec cache tr w v =
      (v.map (cache[·]!.get!)).foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray)
        tr := by
  simp only [WitnessGenerator.rangeCheckVec, WitnessGenerator.num2bitsUnsafe,
    ← Vector.foldr_toList, Vector.toList_map, List.foldr_map]

theorem rangeCheckInputs_append {k : ℕ} (cache : ValueCache p) (tr X : Array (ZMod p)) (w : ℕ)
    (a b p' : Vector ExprRef k) :
    WitnessGenerator.rangeCheckInputs cache (tr ++ X) w a b p' =
      tr ++ WitnessGenerator.rangeCheckInputs cache X w a b p' := by
  simp only [WitnessGenerator.rangeCheckInputs, rangeCheckVec_eq, bits_append]

theorem allocUncheckedUnsafe_append {k : ℕ} (tr X : Array (ZMod p)) (v : Vector (ZMod p) k) :
    WitnessGenerator.allocUncheckedUnsafe (tr ++ X) v =
      tr ++ WitnessGenerator.allocUncheckedUnsafe X v := by
  simp only [WitnessGenerator.allocUncheckedUnsafe, Array.append_assoc]

theorem allocRangeCheckedUnsafe_append {k : ℕ} (tr X : Array (ZMod p)) (w : ℕ)
    (v : Vector (ZMod p) k) :
    WitnessGenerator.allocRangeCheckedUnsafe (tr ++ X) w v =
      tr ++ WitnessGenerator.allocRangeCheckedUnsafe X w v := by
  simp only [WitnessGenerator.allocRangeCheckedUnsafe, WitnessGenerator.allocUncheckedUnsafe,
    Array.append_assoc, bits_append]

theorem checkCarryZeroUnsafe_append [Fact p.Prime] {k : ℕ} (tr X : Array (ZMod p)) (w : ℕ)
    (t : Vector (ZMod p) k) :
    WitnessGenerator.checkCarryZeroUnsafe (tr ++ X) w t =
      tr ++ WitnessGenerator.checkCarryZeroUnsafe X w t := by
  simp only [WitnessGenerator.checkCarryZeroUnsafe]
  rw [foldr_append _ (tr ++ X ++ _), foldr_append _ (X ++ _)]
  apply Array.ext'
  simp

theorem check_lt_wg'_append (w : ℕ) : ∀ (k : ℕ) (tr X : Array (ZMod p)) (L : ZMod p)
    (t₀ t₁ : Vector (ZMod p) k) (sh : Array (ZMod p)),
    WitnessGenerator.check_lt_wg' (tr ++ X) w L t₀ t₁ sh =
      tr ++ WitnessGenerator.check_lt_wg' X w L t₀ t₁ sh
  | 0, tr, X, L, t₀, t₁, sh => by simp [WitnessGenerator.check_lt_wg', Array.append_assoc]
  | k + 1, tr, X, L, t₀, t₁, sh => by
    simp only [WitnessGenerator.check_lt_wg', Array.append_assoc]
    exact check_lt_wg'_append w k tr _ _ _ _ _

theorem checkLtUnsafe_append {k : ℕ} (tr X : Array (ZMod p)) (w : ℕ)
    (t₀ t₁ : Vector (ZMod p) k) :
    WitnessGenerator.checkLtUnsafe (tr ++ X) w t₀ t₁ =
      tr ++ WitnessGenerator.checkLtUnsafe X w t₀ t₁ :=
  check_lt_wg'_append w k tr X 0 t₀ t₁ #[]

/-- The fpmul step only appends to the trace it gets. -/
theorem fpMulUnsafe_append [Fact p.Prime] {k : ℕ} (cache : ValueCache p) (tr : Array (ZMod p))
    (w : ℕ) (a b p' : Vector ExprRef k) :
    fpMulUnsafe cache tr w a b p' = tr ++ fpMulUnsafe cache #[] w a b p' := by
  conv_lhs => rw [← Array.append_empty (xs := tr)]
  simp only [fpMulUnsafe, WitnessGenerator.polyMult, rangeCheckInputs_append, Array.append_assoc,
    allocRangeCheckedUnsafe_append, allocUncheckedUnsafe_append, checkCarryZeroUnsafe_append,
    checkLtUnsafe_append]

/-- The fpmul step reads the cache only at the limbs. -/
theorem fpMulUnsafe_congr [Fact p.Prime] {k : ℕ} {cache cache' : ValueCache p}
    (tr : Array (ZMod p)) (w : ℕ) (a b p' : Vector ExprRef k)
    (h : ∀ e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), cache[e]!.get! = cache'[e]!.get!) :
    fpMulUnsafe cache tr w a b p' = fpMulUnsafe cache' tr w a b p' := by
  have hmem : ∀ (v : Vector ExprRef k) (i : ℕ) (hi : i < k),
      v[i] ∈ v → (v = a ∨ v = b ∨ v = p') → v[i] ∈ WitnessGenerator.gateArgs (.fpmul w k a b p') :=
    fun v i hi hv hv' ↦ by
      rcases hv' with rfl | rfl | rfl <;> simp [WitnessGenerator.gateArgs, hv]
  have hv : ∀ v : Vector ExprRef k, (v = a ∨ v = b ∨ v = p') →
      v.map (cache[·]!.get!) = v.map (cache'[·]!.get!) := fun v hv' ↦
    Vector.ext fun i hi ↦ by
      rw [Vector.getElem_map, Vector.getElem_map]
      exact h _ (hmem v i hi (Vector.getElem_mem hi) hv')
  have hsum : ∀ v : Vector ExprRef k, (v = a ∨ v = b ∨ v = p') →
      ∀ i : Fin k, cache[v[i]]!.get! = cache'[v[i]]!.get! := fun v hv' i ↦
    h _ (hmem v i i.isLt (Vector.getElem_mem i.isLt) hv')
  simp only [fpMulUnsafe, WitnessGenerator.rangeCheckInputs, rangeCheckVec_eq,
    WitnessGenerator.polyMult, hv a (.inl rfl), hv b (.inr (.inl rfl)), hv p' (.inr (.inr rfl)),
    hsum a (.inl rfl), hsum b (.inr (.inl rfl)), hsum p' (.inr (.inr rfl))]

/-- The steps after the quotient put the output limbs right after the trace they get. -/
theorem fpMul_rest_output [Fact p.Prime] {k n : ℕ} (X : Array (ZMod p)) (w : ℕ)
    (r pv : Vector (ZMod p) k) (tv : Vector (ZMod p) n) {t : ℕ} (ht : t < k) :
    (WitnessGenerator.checkLtUnsafe (WitnessGenerator.checkCarryZeroUnsafe
      (WitnessGenerator.allocUncheckedUnsafe (WitnessGenerator.allocRangeCheckedUnsafe X w r) tv)
        w tv) w r pv)[X.size + t]? = some r[t] := by
  rw [← Array.append_empty (xs := WitnessGenerator.allocRangeCheckedUnsafe X w r),
    allocUncheckedUnsafe_append, checkCarryZeroUnsafe_append, checkLtUnsafe_append]
  simp only [WitnessGenerator.allocRangeCheckedUnsafe, WitnessGenerator.allocUncheckedUnsafe]
  rw [← Array.append_empty (xs := X ++ r.toArray), bits_append]
  simp only [Array.append_assoc]
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    Array.getElem?_append_left (by simp; omega), Vector.getElem?_toArray,
    Vector.getElem?_eq_getElem ht]

/-- The fpmul witness holds its output limbs after its first `3kw + (2k - 1) + k(1 + w)` slots.
-/
theorem fpMulUnsafe_output [Fact p.Prime] {k : ℕ} (cache : ValueCache p) (w : ℕ)
    (a b p' : Vector ExprRef k) {t : ℕ} (ht : t < k) :
    (fpMulUnsafe cache #[] w a b p')[3 * k * w + (2 * k - 1) + k * (1 + w) + t]? =
      some (EvalSt.fpMulPureV w k (a.map (cache[·]!.get!)) (b.map (cache[·]!.get!))
        (p'.map (cache[·]!.get!)))[t] := by
  have hX : (WitnessGenerator.allocRangeCheckedUnsafe
      (WitnessGenerator.polyMult cache (WitnessGenerator.rangeCheckInputs cache #[] w a b p') a b).2
      w (natToLimbsV p w k ((∑ i : Fin k, cache[a[i]]!.get!.val * (2 ^ w) ^ i.1) *
        (∑ i : Fin k, cache[b[i]]!.get!.val * (2 ^ w) ^ i.1) /
          ∑ i : Fin k, cache[p'[i]]!.get!.val * (2 ^ w) ^ i.1))).size =
      3 * k * w + (2 * k - 1) + k * (1 + w) := by
    simp only [WitnessGenerator.fpMul.allocRangeCheckedUnsafe_trace_size,
      WitnessGenerator.fpMul.polyMult_size, WitnessGenerator.fpMul.rangeCheckInputs_trace_size,
      WitnessGenerator.num2bits.trace_capacity, Array.size_empty]
    ring
  have hr : EvalSt.fpMulPureV w k (a.map (cache[·]!.get!)) (b.map (cache[·]!.get!))
      (p'.map (cache[·]!.get!)) = natToLimbsV p w k
        ((∑ i : Fin k, cache[a[i]]!.get!.val * (2 ^ w) ^ i.1) *
          (∑ i : Fin k, cache[b[i]]!.get!.val * (2 ^ w) ^ i.1) %
            ∑ i : Fin k, cache[p'[i]]!.get!.val * (2 ^ w) ^ i.1) := by
    simp only [EvalSt.fpMulPureV, Fin.getElem_fin, Vector.getElem_map]
  rw [hr, ← hX]
  exact fpMul_rest_output _ w _ _ _ ht

/-! ### Sizes and outputs -/

theorem size_gateWitness [Fact p.Prime] (g : Gate) (val : ExprRef → ZMod p) :
    (gateWitness g val).size = gateSlots g := by
  cases g with
  | eq0 e => rw [gateWitness_eq0]; rfl
  | share e => rw [gateWitness_share]; rfl
  | isZero e => rw [gateWitness_isZero]; rfl
  | num2bits w e => simp [gateWitness_num2bits, gateSlots, num2bits.numAllocStep]
  | fpmul w k a b p' =>
    rw [gateWitness, WitnessGenerator.gateWitness, WitnessGenerator.fpMul.trace_size_eq,
      ← WitnessGenerator.trace_capacity_eq_gateSlots]
    simp [WitnessGenerator.trace_capacity]

theorem getElem?_append_mid {α : Type} (xs ys zs : Array α) {i : ℕ} (hi : i < ys.size) :
    (xs ++ ys ++ zs)[xs.size + i]? = ys[i]? := by
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

/-- The honest witness holds the step's outputs at the gate's output slots. -/
theorem gateWitness_output [Fact p.Prime] (g : Gate) (val : ExprRef → ZMod p) {t : ℕ}
    (ht : t < g.numAllocStep) :
    (gateWitness g val)[outputOffset g + t]? = some (stepOutputs g val)[t] := by
  cases g with
  | eq0 e => exact absurd ht (Nat.not_lt_zero t)
  | share e =>
    obtain rfl : t = 0 := by simp [Gate.numAllocStep] at ht; omega
    rw [gateWitness_share]
    rfl
  | isZero e =>
    obtain rfl : t = 0 := by simp [Gate.numAllocStep] at ht; omega
    rw [gateWitness_isZero]
    rfl
  | num2bits w e =>
    simp only [Gate.numAllocStep] at ht
    simp [gateWitness_num2bits, stepOutputs, outputOffset, ht]
  | fpmul w k a b p' =>
    simp only [Gate.numAllocStep] at ht
    have hoff : outputOffset (.fpmul w k a b p') = 3 * k * w + (2 * k - 1) + k * (1 + w) := by
      simp [outputOffset, num2bits.numAllocStep]
    have hm : ∀ v : Vector ExprRef k, (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p')) →
        v.map ((valCache val (argsEnd (.fpmul w k a b p')))[·]!.get!) = v.map val :=
      fun v hv ↦ map_read fun e he ↦ getElem?_valCache_argsEnd (hv e he)
    simp only [gateWitness, WitnessGenerator.gateWitness, stepOutputs]
    rw [hoff, fpMulUnsafe_output _ w _ _ _ ht,
      hm a fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hm b fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
      hm p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]]
    rfl

end Clap.SoundComplete
