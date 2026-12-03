import Clap.Model.CircuitEvalSt
import Clap.Model.WitnessGenerator.toWg

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ}

/-! ### Values in a growing heap -/

/-- `σ'` extends `σ`. -/
def Ext (σ σ' : HashConsSt p) : Prop := σ.exprs.isPrefixOf σ'.exprs = true

/-- `e` is a ref of `σ` with value `v` under `Γ`. -/
def HasVal (Γ : VarStore p) (σ : HashConsSt p) (e : ExprRef) (v : Option (ZMod p)) : Prop :=
  e < σ.size ∧ [Γ, σ|e] = v

/-! ### One cache for every ref -/

section Cache

variable {Γ : VarStore p}

/-- The cache never grows past the heap. -/
theorem size_evalWithCache_le {cache : ValueCache p} {e : Expr p} (h : cache.size ≤ e.σ.size) :
    (Expr.evalWithCache Γ cache e).size ≤ e.σ.size := by
  fun_induction Expr.evalWithCache Γ cache e
  · exact h
  · exact h
  · rename_i cache _ expr hsome _ ih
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
  fun_induction Expr.evalWithCache Γ cache e
  · exact h
  · exact h
  · rename_i cache _ expr hsome _ ih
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
def BlockHolds (Γ : VarStore p) (s : ℕ) (vs : Array (ZMod p)) : Prop :=
  ∀ j (h : j < vs.size), Γ[s + j]? = some vs[j]

/-- Each operand of `g` is a ref of `σ` with value `val`. -/
def OperandsEval (Γ : VarStore p) (σ : HashConsSt p) (g : Gate) (val : ExprRef → ZMod p) : Prop :=
  ∀ e ∈ WitnessGenerator.gateArgs g, HasVal Γ σ e (some (val e))

theorem rowsHold_append {Γ : VarStore p} {σ : HashConsSt p} {rows rows' : Array ExprRef} :
    RowsHold Γ σ (rows ++ rows') ↔ RowsHold Γ σ rows ∧ RowsHold Γ σ rows' := by
  simp only [RowsHold, Array.mem_append, or_imp, forall_and]

theorem RowsHold.mono {Γ : VarStore p} {σ σ' : HashConsSt p} {rows : Array ExprRef}
    (h : RowsHold Γ σ rows) (hx : Ext σ σ') : RowsHold Γ σ' rows := fun c hc ↦ by
  have hc' := h c hc
  rw [eval_eq_some_of_wellFormed_of_isPrefixOf (lt_of_eval_eq_some hc') hx]
  exact hc'

theorem blockHolds_append {Γ : VarStore p} {s : ℕ} {vs vs' : Array (ZMod p)} :
    BlockHolds Γ s (vs ++ vs') ↔ BlockHolds Γ s vs ∧ BlockHolds Γ (s + vs.size) vs' := by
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

theorem mem_gateArgs_iff {g : Gate} {e : ExprRef} :
    e ∈ WitnessGenerator.gateArgs g ↔ e ∈ g.exprs := by
  cases g <;> simp [WitnessGenerator.gateArgs, Gate.exprs]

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

/-- `f` of each element, the last element first. -/
def revBlocks {α : Type} (f : α → Array (ZMod p)) (l : List α) : Array (ZMod p) :=
  l.foldr (fun x acc ↦ acc ++ f x) #[]

theorem size_revBlocks {α : Type} {f : α → Array (ZMod p)} {m : ℕ} (hf : ∀ x, (f x).size = m) :
    ∀ l : List α, (revBlocks f l).size = l.length * m
  | [] => by simp [revBlocks]
  | x :: l => by
    have ih := size_revBlocks hf l
    simp only [revBlocks, List.foldr_cons] at ih ⊢
    rw [Array.size_append, ih, hf, List.length_cons, Nat.succ_mul]

/-- The bits of each limb, the top limb first, as the range checks allocate them. -/
def limbBits (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : Array (ZMod p) :=
  revBlocks (fun x ↦ (num2bitsLsbPureV w x).toArray) v.toList

theorem size_limbBits (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : (limbBits w v).size = k * w := by
  rw [limbBits, size_revBlocks (m := w) (fun _ ↦ by simp), Vector.length_toList]

/-- Coefficient `j` of the product of the polynomials with coefficients `x` and `y`. -/
def mulCoeff {k : ℕ} (x y : Vector (ZMod p) k) (j : ℕ) : ZMod p :=
  ∑ ij ∈ Finset.antidiagonal j, x[ij.1]?.getD 0 * y[ij.2]?.getD 0

/-- `check_lt`'s block from the running flag `L` and the limbs from the top, as each limb's bits,
inverse and isZero flag, and then the running flags. -/
def ltWitness (w : ℕ) : (k : ℕ) → ZMod p → Vector (ZMod p) k → Vector (ZMod p) k →
    Array (ZMod p) × Array (ZMod p)
  | 0, _, _, _ => (#[], #[])
  | k + 1, L, r, q =>
    let δ := r[k] - q[k]
    let isz : ZMod p := if δ = 0 then 1 else 0
    let L' := L + (1 - isz) - L * (1 - isz)
    let rest := ltWitness w k L' (Vector.ofFn fun i : Fin k ↦ r[i.castSucc])
      (Vector.ofFn fun i : Fin k ↦ q[i.castSucc])
    ((num2bitsLsbPureV w ((1 - L) * (δ + (2 ^ w - 1)))).toArray ++ #[δ⁻¹, isz] ++ rest.1,
      #[L'] ++ rest.2)

theorem size_ltWitness (w : ℕ) :
    ∀ (k : ℕ) (L : ZMod p) (r q : Vector (ZMod p) k),
      (ltWitness w k L r q).1.size = k * (w + 2) ∧ (ltWitness w k L r q).2.size = k
  | 0, _, _, _ => by simp [ltWitness]
  | k + 1, L, r, q => by
    have ih1 : ∀ L r q, (ltWitness w k L r q).1.size = k * (w + 2) :=
      fun L r q ↦ (size_ltWitness w k L r q).1
    have ih2 : ∀ L r q, (ltWitness w k L r q).2.size = k :=
      fun L r q ↦ (size_ltWitness w k L r q).2
    simp only [ltWitness, Array.size_append, ih1, ih2, Vector.size_toArray, List.size_toArray,
      List.length_cons, List.length_nil]
    constructor <;> ring

/-- The quotient limbs of an honest fpmul block. -/
def fpMulQ (w k : ℕ) (av bv pv : Vector (ZMod p) k) : Vector (ZMod p) k :=
  natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv)

/-- The honest fpmul block before the output limbs. -/
def fpMulPre (w k : ℕ) (av bv pv : Vector (ZMod p) k) : Array (ZMod p) :=
  limbBits w av ++ limbBits w bv ++ limbBits w pv ++
    ((List.range (2 * k - 1)).map (mulCoeff av bv)).toArray ++ (fpMulQ w k av bv pv).toArray ++
    limbBits w (fpMulQ w k av bv pv)

/-- The coefficients of `a·b - p'·q - r`, which the carry rows check. -/
def fpMulT (w k : ℕ) (av bv pv : Vector (ZMod p) k) : List (ZMod p) :=
  (List.range (2 * k - 1)).map fun j ↦ mulCoeff av bv j - mulCoeff pv (fpMulQ w k av bv pv) j -
    (EvalSt.fpMulPureV w k av bv pv)[j]?.getD 0

/-- The honest fpmul block after the output limbs. -/
def fpMulPost [Fact p.Prime] (w k : ℕ) (av bv pv : Vector (ZMod p) k) : Array (ZMod p) :=
  let r := EvalSt.fpMulPureV w k av bv pv
  let c := WitnessGenerator.carry w (fpMulT w k av bv pv) 0
  let off : ZMod p := ((2 * k - 1 : ℕ) : ZMod p) * 2 ^ (w + 1)
  let lt := ltWitness w k 0 r pv
  limbBits w r ++ (fpMulT w k av bv pv).toArray ++ c.toArray ++
    revBlocks (fun x ↦ (num2bitsLsbPureV (w + Nat.clog 2 (2 * k - 1) + 2) (x + off)).toArray) c ++
    lt.1 ++ lt.2

/-- The block an honest prover writes for an fpmul gate on limbs `av`, `bv` and `pv`. -/
def fpMulWitness [Fact p.Prime] (w k : ℕ) (av bv pv : Vector (ZMod p) k) : Array (ZMod p) :=
  fpMulPre w k av bv pv ++ (EvalSt.fpMulPureV w k av bv pv).toArray ++ fpMulPost w k av bv pv

/-- The block an honest prover writes for `g`. -/
def gateWitness [Fact p.Prime] : Gate → (ExprRef → ZMod p) → Array (ZMod p)
  | .eq0 _, _ => #[]
  | .share e, val => #[val e]
  | .isZero e, val => #[(val e)⁻¹, if val e = 0 then 1 else 0]
  | .num2bits w e, val => (num2bitsLsbPureV w (val e)).toArray
  | .fpmul w k a b p', val => fpMulWitness w k (a.map val) (b.map val) (p'.map val)

/-- If the operands have values `val` and the rows hold then the step holds. -/
def GateSound (Γ : VarStore p) (σ σ' : HashConsSt p) (s : ℕ) (g : Gate) (val : ExprRef → ZMod p)
    (rows : Array ExprRef) : Prop :=
  OperandsEval Γ σ g val → RowsHold Γ σ' rows → StepHolds Γ s g val

/-- If the operands have values `val`, the step's constraint holds and the block is honest then
the rows hold. -/
def GateComplete [Fact p.Prime] (Γ : VarStore p) (σ σ' : HashConsSt p) (s : ℕ) (g : Gate)
    (val : ExprRef → ZMod p) (rows : Array ExprRef) : Prop :=
  OperandsEval Γ σ g val → stepConstraint g val → BlockHolds Γ s (gateWitness g val) →
    RowsHold Γ σ' rows

/-- Two model states with the same counter, store and constraints are equal. -/
theorem evalSt_ext {a b : EvalSt p} (h₁ : a.numAlloc = b.numAlloc) (h₂ : a.varStore = b.varStore)
    (h₃ : a.constraints ↔ b.constraints) : a = b := by
  obtain ⟨n, Γ, C⟩ := a
  obtain ⟨n', Γ', C'⟩ := b
  simp only at h₁ h₂ h₃
  subst h₁ h₂
  rw [propext h₃]

theorem alloc_nil {st : EvalSt p} : st.alloc (#v[] : Vector (ZMod p) 0) = st := by
  refine evalSt_ext (by simp) ?_ Iff.rfl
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
    refine evalSt_ext rfl rfl ?_
    simp only [EvalSt.constraints_addConstraint, EvalSt.constraints_assertAllocated,
      Option.getD_some]
    constructor
    · rintro ⟨⟨⟨hc, _⟩, h1⟩, h2⟩
      exact ⟨hc, h1, h2⟩
    · rintro ⟨hc, h1, h2⟩
      exact ⟨⟨⟨hc, fun x hx ↦ by simp at hx; subst hx; exact hm⟩, h1⟩, h2⟩
  | fpmul w k a b p' =>
    have hmap : ∀ v : Vector ExprRef k, (∀ i (hi : i < k), v[i] ∈ WitnessGenerator.gateArgs
        (.fpmul w k a b p')) → v.map (fun e ↦ ([st.varStore, σ|e]).getD 0) = v.map val :=
      fun v hvv ↦ Vector.ext fun i hi ↦ by
        simp only [Vector.getElem_map]
        rw [hv _ (hvv i hi)]
        rfl
    have ha := hmap a fun i hi ↦ by simp [WitnessGenerator.gateArgs, Vector.getElem_mem]
    have hb := hmap b fun i hi ↦ by simp [WitnessGenerator.gateArgs, Vector.getElem_mem]
    have hp := hmap p' fun i hi ↦ by simp [WitnessGenerator.gateArgs, Vector.getElem_mem]
    obtain ⟨n, Γ, C⟩ := st
    rw [EvalSt.step_fpmul, EvalSt.stepFpmul_mk]
    simp only [] at ha hb hp ⊢
    rw [ha, hb, hp]
    refine evalSt_ext rfl rfl ?_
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
      have := (EvalSt.constraints_stepEq0 (st := st) (σ := σ) (e! := e) ▸ h).2
      show ([st.varStore, σ|e]).isSome
      rw [show [st.varStore, σ|e] = some 0 from this]
      rfl
    | share e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      exact (EvalSt.constraints_stepShare ▸ h).2
    | isZero e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      exact (EvalSt.constraints_stepIsZero ▸ h).2
    | num2bits w e' =>
      simp only [WitnessGenerator.gateArgs, List.mem_singleton] at he
      subst he
      exact (EvalSt.constraints_stepNum2bits ▸ h).2.1
    | fpmul w k a b p' =>
      have := (EvalSt.constraints_stepFpmul ▸ h).2.1
      exact this e (by simpa [WitnessGenerator.gateArgs, or_assoc] using he)

theorem outputOffset_add_numAllocStep_le (g : Gate) :
    outputOffset g + g.numAllocStep ≤ gateSlots g := by
  cases g with
  | fpmul w k a b p' =>
    simp only [outputOffset, Gate.numAllocStep, gateSlots, fpMul.numAllocStep,
      num2bits.numAllocStep, isZero.numAllocStep]
    split
    · subst_vars; simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have h2 : 8 * (j + 1) - 4 = 8 * j + 4 := by omega
      rw [h1, h2]
      nlinarith [Nat.zero_le ((2 * (j + 1) - 2) * (w + Nat.clog 2 (2 * j + 1) + 2))]
  | _ => simp [outputOffset, gateSlots, eq0.numAllocStep, share.numAllocStep,
      isZero.numAllocStep, num2bits.numAllocStep]

theorem size_revBlocks_bits (W : ℕ) (f : ZMod p → ZMod p) (l : List (ZMod p)) :
    (revBlocks (fun x ↦ (num2bitsLsbPureV W (f x)).toArray) l).size = l.length * W :=
  size_revBlocks (fun _ ↦ by simp) l

theorem size_fpMulPre (w k : ℕ) (av bv pv : Vector (ZMod p) k) :
    (fpMulPre w k av bv pv).size = 3 * k * w + (2 * k - 1) + k * (1 + w) := by
  simp only [fpMulPre, Array.size_append, size_limbBits, List.size_toArray, List.length_map,
    List.length_range, Vector.size_toArray]
  ring

theorem size_fpMulPost [Fact p.Prime] (w k : ℕ) (av bv pv : Vector (ZMod p) k) :
    (fpMulPost w k av bv pv).size = k * w + (2 * k - 1) + (2 * k - 1 - 1) +
      (2 * k - 1 - 1) * (w + Nat.clog 2 (2 * k - 1) + 2) + k * (w + 2) + k := by
  have hlt := size_ltWitness w k 0 (EvalSt.fpMulPureV w k av bv pv) pv
  simp only [fpMulPost, fpMulT, Array.size_append, size_limbBits, List.size_toArray,
    List.length_map, List.length_range, WitnessGenerator.fpMul.carry_length, size_revBlocks_bits,
    hlt.1, hlt.2]

theorem size_gateWitness [Fact p.Prime] (g : Gate) (val : ExprRef → ZMod p) :
    (gateWitness g val).size = gateSlots g := by
  cases g with
  | fpmul w k a b p' =>
    simp only [gateWitness, fpMulWitness, Array.size_append, size_fpMulPre, size_fpMulPost,
      Vector.size_toArray, gateSlots, fpMul.numAllocStep, num2bits.numAllocStep,
      isZero.numAllocStep]
    split
    · subst_vars
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have h2 : 2 * j + 1 - 1 = 2 * j := by omega
      have h3 : 8 * (j + 1) - 4 = 8 * j + 4 := by omega
      have h4 : 2 * (j + 1) - 2 = 2 * j := by omega
      rw [h1, h2, h3, h4]
      ring
  | _ => simp [gateWitness, gateSlots, eq0.numAllocStep, share.numAllocStep, isZero.numAllocStep,
      num2bits.numAllocStep]

theorem getElem?_append_mid {α : Type} (xs ys zs : Array α) {i : ℕ} (hi : i < ys.size) :
    (xs ++ ys ++ zs)[xs.size + i]? = ys[i]? := by
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

/-- The honest block holds the step's outputs at the gate's output slots. -/
theorem gateWitness_output [Fact p.Prime] (g : Gate) (val : ExprRef → ZMod p) {t : ℕ}
    (ht : t < g.numAllocStep) :
    (gateWitness g val)[outputOffset g + t]? = some (stepOutputs g val)[t] := by
  cases g with
  | eq0 e => exact absurd ht (Nat.not_lt_zero t)
  | share e =>
    obtain rfl : t = 0 := by simp [Gate.numAllocStep] at ht; omega
    rfl
  | isZero e =>
    obtain rfl : t = 0 := by simp [Gate.numAllocStep] at ht; omega
    rfl
  | num2bits w e =>
    simp only [Gate.numAllocStep] at ht
    simp [gateWitness, stepOutputs, outputOffset, ht]
  | fpmul w k a b p' =>
    simp only [Gate.numAllocStep] at ht
    have hoff : outputOffset (.fpmul w k a b p') =
        (fpMulPre w k (a.map val) (b.map val) (p'.map val)).size := by
      rw [size_fpMulPre]
      simp [outputOffset, num2bits.numAllocStep]
    simp only [gateWitness, fpMulWitness, stepOutputs]
    rw [hoff, getElem?_append_mid _ _ _ (by simpa using ht)]
    simp [ht]
    rfl

end Clap.SoundComplete
