import Clap.Model.CircuitEvalSt
import Clap.Model.WitnessGenerator.toWg

namespace Clap.SoundComplete

open HashConsM ConstraintSystem
open WitnessGenerator (fpMulUnsafe)
open EvalSt (limbsVal stepConstraint stepOutputs)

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

/-- A ref up to the evaluated one that is in the heap is in the cache. -/
theorem lt_size_evalWithCache_of_le {cache : ValueCache p} {e : Expr p} {r : ℕ}
    (hr : r ≤ e.ref) (hσ : r < e.σ.size) :
    r < (Expr.evalWithCache Γ cache e).size := by
  fun_induction Expr.evalWithCache Γ cache e with
  | case1 _ h => exact Nat.lt_of_le_of_lt hr h
  | case2 _ _ hnone => exact Nat.lt_of_lt_of_le hσ (Array.getElem?_eq_none_iff.mp hnone)
  | case3 _ _ _ _ _ ih => exact ih

/-- The cache up to `m` holds the value of every ref of the heap up to `m`. -/
theorem getElem?_evalWithCache_of_le {σ : HashConsSt p} {m r : ℕ} (hr : r ≤ m) :
    (Expr.evalWithCache Γ #[] ⦃m, σ⦄)[r]? = if r < σ.size then some [Γ, σ|r] else none := by
  split
  · rename_i hσ
    have hlt := lt_size_evalWithCache_of_le (Γ := Γ) (cache := #[]) (e := ⦃m, σ⦄) hr hσ
    rw [Array.getElem?_eq_getElem hlt,
      getElem_evalWithCache (Γ := Γ) (cache := #[]) (e := ⦃m, σ⦄)
        (fun r hr ↦ absurd hr (Nat.not_lt_zero r)) r hlt]
    exact congrArg some (eval_eq_evalRec (e := ⦃r, σ⦄) hσ).symm
  · rename_i hσ
    have hle := size_evalWithCache_le (Γ := Γ) (cache := #[]) (e := ⦃m, σ⦄) (Nat.zero_le _)
    exact Array.getElem?_eq_none (by simp only at hle; omega)

/-- One cache over the whole heap holds the value of every ref. -/
theorem getElem?_evalWithCache_last {σ : HashConsSt p} (r : ExprRef) :
    (Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄)[r]? =
      if r < σ.size then some [Γ, σ|r] else none := by
  rcases Nat.lt_or_ge r σ.size with hr | hr
  · exact getElem?_evalWithCache_of_le (Nat.le_sub_one_of_lt hr)
  · rw [if_neg (Nat.not_lt.mpr hr)]
    exact Array.getElem?_eq_none (Nat.le_trans (size_evalWithCache_le (Γ := Γ) (cache := #[])
      (e := ⦃σ.size - 1, σ⦄) (Nat.zero_le _)) hr)

end Cache

/-- Every row has value zero. -/
def RowsHold (Γ : VarStore p) (σ : HashConsSt p) (rows : Array ExprRef) : Prop :=
  ∀ c ∈ rows, [Γ, σ|c] = some 0

/-- The slots from `s` hold `vs`. -/
def SlotsHold (Γ : VarStore p) (s : ℕ) (vs : Array (ZMod p)) : Prop :=
  ∀ j (h : j < vs.size), Γ[s + j]? = some vs[j]

/-- Each operand of `g` is a ref of `σ` with value `val`. -/
def OperandsEval (Γ : VarStore p) (σ : HashConsSt p) (g : Gate) (val : ExprRef → ZMod p) : Prop :=
  ∀ e ∈ Gate.args g, HasVal Γ σ e (some (val e))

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

/-- The step's constraint holds and its outputs sit at the gate's output slots. -/
def StepHolds (Γ : VarStore p) (s : ℕ) (g : Gate) (val : ExprRef → ZMod p) : Prop :=
  stepConstraint g val ∧ ∀ t (ht : t < g.numAllocStep),
    Γ[s + outputOffset g + t]? = some (stepOutputs g val)[t]

/-- The end of the nodes `runStep` fills for `g`. -/
def argsEnd (g : Gate) : ℕ :=
  match (Gate.args g).max? with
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

theorem lt_argsEnd {g : Gate} {e : ExprRef} (h : e ∈ Gate.args g) :
    e < argsEnd g := by
  have hle := List.le_max?_getD_of_mem (k := 0) h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem h)
  rw [hm, Option.getD_some] at hle
  simp only [argsEnd, hm]
  exact Nat.lt_succ_of_le hle

/-- The cache of `gateWitness` holds `val` at each operand. -/
theorem getElem?_valCache_argsEnd {g : Gate} {val : ExprRef → ZMod p} {e : ExprRef}
    (h : e ∈ Gate.args g) : (valCache val (argsEnd g))[e]? = some (some (val e)) :=
  getElem?_valCache (lt_argsEnd h)

/-! ### The witnesses as values -/

theorem gateWitness_eq0 [Fact p.Prime] (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.eq0 e) val = #[] :=
  rfl

theorem gateWitness_share [Fact p.Prime] (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.share e) val = #[val e] := by
  rw [gateWitness, WitnessGenerator.gateWitness, WitnessGenerator.share,
    get!_of_getElem? (getElem?_valCache_argsEnd (e := e) (by simp [Gate.args]))]
  rfl

theorem gateWitness_isZero [Fact p.Prime] (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.isZero e) val = #[(val e)⁻¹, if val e = 0 then 1 else 0] := by
  have h := get!_of_getElem? (getElem?_valCache_argsEnd (val := val) (g := .isZero e) (e := e)
    (by simp [Gate.args]))
  simp only [gateWitness, WitnessGenerator.gateWitness, WitnessGenerator.isZeroUnsafe, h,
    beq_iff_eq, Array.empty_append]
  rfl

theorem gateWitness_num2bits [Fact p.Prime] (w : ℕ) (e : ExprRef) (val : ExprRef → ZMod p) :
    gateWitness (.num2bits w e) val = (num2bitsLsbPureV w (val e)).toArray := by
  have h := get!_of_getElem? (getElem?_valCache_argsEnd (val := val) (g := .num2bits w e)
    (e := e) (by simp [Gate.args]))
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

/-- The bits of each value of `v`, the last value first, as the range checks write them. -/
def rcBits (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : Array (ZMod p) :=
  v.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) #[]

/-- The honest fpmul block on limb values, piece by piece. -/
def fpMulBlock [Fact p.Prime] (w : ℕ) {k : ℕ} (av bv pv : Vector (ZMod p) k) :
    Array (ZMod p) :=
  let qv := natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv)
  let rv := EvalSt.fpMulPureV w k av bv pv
  let ab := WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv
  let tv := (Vector.range (2 * k - 1)).map (ab - WitnessGenerator.toCompPoly pv *
    WitnessGenerator.toCompPoly qv - WitnessGenerator.toCompPoly rv).coeff
  rcBits w av ++ (rcBits w bv ++ (rcBits w pv ++ ((Array.range (2 * k - 1)).map ab.coeff ++
    (qv.toArray ++ (rcBits w qv ++ (rv.toArray ++ (rcBits w rv ++ (tv.toArray ++
      (WitnessGenerator.checkCarryZeroUnsafe #[] w tv ++
        WitnessGenerator.checkLtUnsafe #[] w rv pv)))))))))

/-- The fpmul witness is the honest block on the values the cache holds at the limbs. -/
theorem fpMulUnsafe_slices [Fact p.Prime] {k : ℕ} (cache : ValueCache p) (w : ℕ)
    (a b p' : Vector ExprRef k) :
    WitnessGenerator.fpMulUnsafe cache #[] w a b p' =
      fpMulBlock w (a.map (cache[·]!.get!)) (b.map (cache[·]!.get!))
        (p'.map (cache[·]!.get!)) := by
  simp only [fpMulBlock, rcBits, ← Array.append_assoc, ← bits_append,
    ← checkCarryZeroUnsafe_append, ← checkLtUnsafe_append, Array.append_empty]
  simp only [WitnessGenerator.fpMulUnsafe, WitnessGenerator.polyMult,
    WitnessGenerator.rangeCheckInputs, rangeCheckVec_eq, WitnessGenerator.allocRangeCheckedUnsafe,
    WitnessGenerator.allocUncheckedUnsafe, EvalSt.fpMulPureV, limbsVal, Vector.getElem_map,
    Fin.getElem_fin]

/-- The bits of a list of values take `w` slots per value. -/
theorem size_foldr_bits (w : ℕ) : ∀ l : List (ZMod p),
    (l.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) #[]).size = l.length * w
  | [] => by simp
  | x :: l => by
    simp only [List.foldr_cons, Array.size_append, size_foldr_bits w l, Vector.size_toArray,
      List.length_cons]
    ring

/-- The bits of `v` take `k * w` slots. -/
theorem size_rcBits (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : (rcBits w v).size = k * w := by
  rw [rcBits, ← Vector.foldr_toList, size_foldr_bits, Vector.length_toList]

theorem getElem?_append_mid {α : Type} {xs ys zs : Array α} {m i : ℕ} (hm : xs.size = m)
    (hi : i < ys.size) : (xs ++ ys ++ zs)[m + i]? = ys[i]? := by
  rw [← hm, Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

/-- The fpmul witness holds its output limbs after its first `3kw + (2k - 1) + k(1 + w)` slots.
-/
theorem fpMulUnsafe_output [Fact p.Prime] {k : ℕ} (cache : ValueCache p) (w : ℕ)
    (a b p' : Vector ExprRef k) {t : ℕ} (ht : t < k) :
    (fpMulUnsafe cache #[] w a b p')[3 * k * w + (2 * k - 1) + k * (1 + w) + t]? =
      some (EvalSt.fpMulPureV w k (a.map (cache[·]!.get!)) (b.map (cache[·]!.get!))
        (p'.map (cache[·]!.get!)))[t] := by
  rw [fpMulUnsafe_slices, fpMulBlock, ← Array.append_assoc, ← Array.append_assoc,
    ← Array.append_assoc, ← Array.append_assoc, ← Array.append_assoc, ← Array.append_assoc,
    getElem?_append_mid, Vector.getElem?_toArray, Vector.getElem?_eq_getElem ht]
  · simp only [Array.size_append, size_rcBits, Array.size_map, Array.size_range,
      Vector.size_toArray]
    ring
  · simpa using ht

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
    have hm : ∀ v : Vector ExprRef k, (∀ e ∈ v, e ∈ Gate.args (.fpmul w k a b p')) →
        v.map ((valCache val (argsEnd (.fpmul w k a b p')))[·]!.get!) = v.map val :=
      fun v hv ↦ map_read fun e he ↦ getElem?_valCache_argsEnd (hv e he)
    simp only [gateWitness, WitnessGenerator.gateWitness, stepOutputs]
    rw [hoff, fpMulUnsafe_output _ w _ _ _ ht,
      hm a fun e he ↦ by simp [Gate.args, he],
      hm b fun e he ↦ by simp [Gate.args, he],
      hm p' fun e he ↦ by simp [Gate.args, he]]
    rfl

end Clap.SoundComplete
