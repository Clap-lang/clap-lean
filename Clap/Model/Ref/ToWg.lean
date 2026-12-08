import Clap.Model.WitnessGenerator.toWg
import CompPoly.Univariate.Basic

/-!
The witness generator before `gateWitness`, with the fpmul definitions that changed verbatim in
`Ref` and `runStepRef`, `runLoopRef` and `run?Ref` verbatim but for the names.
-/

namespace Clap.WitnessGenerator

namespace Ref

section FpMulImplementation

open CompPoly HashConsM

variable {p : ℕ} {var : Type}

def insertListInCache
  (cache : ValueCache p) (trace : Array (ZMod p))
  (l : List (ZMod p))
:
  HashConsM p (ValueCache p × List (BoundRef p))
:= do
  let refs ← l.mapM .mkConstant
  let varStore := (Std.ExtTreeMap.ofArray (trace.zipIdx.map Prod.swap))
  let σ ← get
  let cache := refs.foldr (λ ref cache => Expr.evalWithCache varStore cache ⦃ref, σ⦄) cache
  return (cache, refs)

def insertVecInCache
  {k}
  (cache : ValueCache p) (trace : Array (ZMod p))
  (vec : Vector (ZMod p) k)
:
  HashConsM p (ValueCache p × Vector (BoundRef p) k)
:= do
  let refs ← vec.mapM .mkConstant
  let varStore := (Std.ExtTreeMap.ofArray (trace.zipIdx.map Prod.swap))
  let σ ← get
  let cache := refs.foldr (λ ref cache => Expr.evalWithCache varStore cache ⦃ref, σ⦄) cache
  return (cache, refs)

def checkCarryZeroUnsafe {k : ℕ} [Fact (Nat.Prime p)]
  (cache : ValueCache p) (trace : Array (ZMod p)) (w : ℕ) (t : Vector ExprRef k)
: HashConsM p (Array (ZMod p)) := do
  let carry : List (ZMod p) := carry w (t.toList.map (cache[·]!.get!)) 0
  let trace := trace ++ carry
  let (cache, carry_constants) ← insertListInCache cache trace (carry.map (· + (2 ^ (w + 1) * k)))
  return carry_constants.foldr (init := trace) fun c trace ↦
    num2bitsUnsafe cache trace (w + Nat.clog 2 k + 2) c


def mkOr {p} (a b : BoundRef p) : HashConsM p (BoundRef p) := do
  (←a + b) - (←a*b)

def mkNot {p} (a : BoundRef p) : HashConsM p (BoundRef p) := do
  (←mkConstant 1) - a

/-- `ConstraintSystem.check_lt_impl`'s trace: per limb its num2bits bits and isZero values, then,
after the last limb, the shared flags `isLt'` collected in `shares`. -/
def check_lt_wg' {k : ℕ}
  (cache : ValueCache p) (trace : Array (ZMod p)) (w : ℕ)
  (isLt : HashConsM.BoundRef p)
  (t₀ : Vector (HashConsM.BoundRef p) k) (t₁ : Vector (HashConsM.BoundRef p) k)
  (shares : Array (ZMod p))
: HashConsM p (ValueCache p × Array (ZMod p)) :=
  match k with
  | .zero => return (cache, trace ++ shares)
  | .succ k => do
    let tδ ← t₀[Fin.last k] - t₁[Fin.last k]
    let x ←(←(←.mkConstant 1) - isLt) * (←(tδ + (←.mkConstant ((2 ^ w : ZMod p) - 1))))
    let varStore := (Std.ExtTreeMap.ofArray (trace.zipIdx.map Prod.swap))
    let cache := Expr.evalWithCache varStore cache ⦃x, ←get⦄
    let trace := num2bitsUnsafe cache trace w x

    -- The cache must contain tδ because it is a subexpression of x
    let trace := isZeroUnsafe cache trace tδ
    let isZero := trace.back!

    let isLt' ← mkOr isLt (←(←mkConstant 1) - (←mkConstant isZero))

    let varStore := (Std.ExtTreeMap.ofArray (trace.zipIdx.map Prod.swap))
    let cache := Expr.evalWithCache varStore cache ⦃isLt', ←get⦄
    let shares := shares.push cache[isLt']!.get!

    check_lt_wg' cache trace w isLt' (Vector.ofFn (fun i ↦ t₀[(i.castSucc)])) (Vector.ofFn (fun i ↦ t₁[(i.castSucc)])) shares


def checkLtUnsafe {k : ℕ}
  (cache : ValueCache p) (trace : Array (ZMod p))
  (w : ℕ) (t₀ : Vector (HashConsM.BoundRef p) k) (t₁ : Vector (HashConsM.BoundRef p) k)
: HashConsM p (ValueCache p × Array (ZMod p)) := do
  check_lt_wg' cache trace w (←mkConstant 0) t₀ t₁ #[]

def allocUncheckedUnsafe
  {k : ℕ}
  (cache : ValueCache p) (trace : Array (ZMod p))
  (values : Vector ExprRef k)
: Array (ZMod p) :=
  trace ++ values.toArray.map (cache[·]!.get!)

def allocRangeCheckedUnsafe
  {k : ℕ}
  (cache : ValueCache p) (trace : Array (ZMod p))
  (width : ℕ)
  (values : Vector ExprRef k)
: Array (ZMod p) :=
  let trace := allocUncheckedUnsafe cache trace values
  rangeCheckVec cache trace width values


def fpMulUnsafe {k : ℕ} [Fact (Nat.Prime p)]
  (cache : ValueCache p) (trace : Array (ZMod p))
  (width : ℕ) (a b p' : Vector ExprRef k)
: HashConsM p (ValueCache p × Array (ZMod p)) := do
  let trace := rangeCheckInputs cache trace width a b p'

  let (ab, trace) := polyMult cache trace a b

  let a_val : ℕ := ∑ i : Fin k, cache[a[i]]!.get!.val * (2 ^ width) ^ i.1
  let b_val : ℕ := ∑ i : Fin k, cache[b[i]]!.get!.val * (2 ^ width) ^ i.1
  let p_val : ℕ := ∑ i : Fin k, cache[p'[i]]!.get!.val * (2 ^ width) ^ i.1
  let q_val : ℕ := (a_val * b_val) / p_val
  let r_val : ℕ := (a_val * b_val) % p_val

  let q_vec := natToLimbsV (p := p) width k q_val
  let (cache, q_vec_constants) ← insertVecInCache cache trace q_vec
  let trace := allocRangeCheckedUnsafe cache trace width q_vec_constants

  let r_vec := natToLimbsV (p := p) width k r_val
  let (cache, r_vec_constants) ← insertVecInCache cache trace r_vec
  let trace := allocRangeCheckedUnsafe cache trace width r_vec_constants

  let t := ab - toCompPoly (p'.map (cache[·]!.get!)) * toCompPoly q_vec - toCompPoly r_vec
  let (cache, t_vec_constants) ← insertVecInCache cache trace (Vector.range (2 * k - 1) |>.map t.coeff)
  let trace := allocUncheckedUnsafe cache trace t_vec_constants

  let trace ← checkCarryZeroUnsafe cache trace width t_vec_constants

  checkLtUnsafe cache trace width r_vec_constants p'

end FpMulImplementation

namespace fpMul

@[simp, grind=]
lemma allocUncheckedUnsafe_trace_size
  {p} {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {values : Vector ExprRef k}
:
  (allocUncheckedUnsafe cache trace values).size = trace.size + k
:= by
  grind [allocUncheckedUnsafe]

@[simp, grind=]
lemma allocRangeCheckedUnsafe_trace_size
  {p} {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width}
  {values : Vector ExprRef k}
:
  (allocRangeCheckedUnsafe cache trace width values).size = trace.size + k*(num2bits.trace_capacity width + 1)
:= by
  grind [allocRangeCheckedUnsafe]

@[simp, grind =]
lemma insertListInCache_length
  {p}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {list : List (ZMod p)}
  {σ}
:
  ((insertListInCache cache trace list).run σ).1.2.length =
  list.length
:= by
  simp [insertListInCache]
  induction' list with head tail ih generalizing σ cache trace
  . rfl
  . simp_rw [
      ←HashConsM.getHashConsState.eq_def,
      ←HashConsM.getResult.eq_def,
    ] at ⊢ ih
    simp

@[simp, grind =]
lemma checkCarryZeroUnsafe_trace_size
  {p} [Fact p.Prime] {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width}
  {t : Vector ExprRef k}
  {σ}
:
  ((checkCarryZeroUnsafe cache trace width t).run σ).1.size =
  trace.size +
    (k-1) +
    (k-1) * (
      num2bits.trace_capacity (width + Nat.clog 2 k + 2)
    )
:= by
  simp [
    checkCarryZeroUnsafe,
    ←HashConsM.getResult.eq_def
  ]

  set carry := carry width (List.map (fun x => cache[x]!.get!) t.toList) (0 : ZMod p)
  have h_carry_length : carry.length = k-1 := by
    grind
  clear_value carry

  obtain ⟨trace⟩ := trace
  simp

  set cache' := ((insertListInCache _ _ _).getResult σ).1
  set carry_constants := ((insertListInCache _ _ _).getResult σ).2
  have h_carry_constants : carry_constants.length = k - 1 :=  by
    subst carry_constants
    simp [HashConsM.getResult, insertListInCache_length, h_carry_length]
  clear_value cache'
  clear_value carry_constants

  obtain _ | ⟨k⟩ := k
  . grind
  . simp at *
    have : trace.length + k = (trace ++ carry).toArray.size := by grind
    rewrite [this]
    set width' := width + Nat.clog _ _ + 2
    clear_value width'
    rewrite [←h_carry_constants]
    clear this h_carry_constants h_carry_length
    induction carry_constants
    . grind
    . grind

@[simp, grind =]
lemma check_lt_wg'_trace_size
  {p} [Fact p.Prime] {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width}
  {isLt : HashConsM.BoundRef p}
  {t1 t2 : Vector ExprRef k}
  {shares : Array (ZMod p)}
  {σ}
:
  ((check_lt_wg' cache trace width isLt t1 t2 shares).run σ).1.2.size =
  trace.size + k*(num2bits.trace_capacity width + isZero.trace_capacity) + shares.size + k
:= by
  induction' k with k ih generalizing cache trace width isLt σ shares
  . unfold check_lt_wg'
    change (trace ++ shares).size = _
    simp
  . unfold check_lt_wg'
    simp
    rewrite [ih]
    grind

@[simp, grind =]
lemma checkLtUnsafe_trace_size
  {p} [Fact p.Prime] {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width}
  {t1 t2 : Vector ExprRef k}
  {σ}
:
  ((checkLtUnsafe cache trace width t1 t2).run σ).1.2.size =
  trace.size + k*(num2bits.trace_capacity width + isZero.trace_capacity + 1)
:= by
  simp [checkLtUnsafe]
  ring

@[simp, grind =]
lemma trace_size_eq
  {p} [Fact p.Prime] {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width : ℕ}
  (a b p' : Vector ExprRef k)
  {σ}
:
  ((fpMulUnsafe cache trace width a b p').run σ).1.2.size = trace.size + fpMul.trace_capacity k width
:= by
  simp [fpMulUnsafe, fpMul.trace_capacity]
  grind

end fpMul

end Ref

variable {p : ℕ}

/-- One gate of `run?`: fill the cache for its arguments, then append its values to the trace -/
def runStepRef [Fact (Nat.Prime p)] (acc : ValueCache p × ℕ × Array (ZMod p)) (gi : Gate × ℕ) :
    ExceptT String (HashConsM p) (ValueCache p × ℕ × Array (ZMod p)) := do
  let (cache, done, trace) := acc
  let (gate, g) := gi
  let args := Gate.args gate
  let hi := match args.max? with
    | some m => m + 1
    | none => 0
  let σ ← get
  let cache := fillCache σ trace cache done hi
  let missing := args.any fun e ↦ (cache[e]?).join.isNone
  -- Refill from node 0 when a node was evaluated before its variable was in the trace.
  let cache := if missing then fillCache σ trace cache 0 hi else cache
  let done := max done hi
  for e in args do
    if (cache[e]?).join.isNone then
      throw s!"witness generation: gate {g} reads e{e}, which has no value (it mentions a \
        slot that is not in the trace yet)"
  match gate with
  | .eq0 e => return (cache, done, eq0 cache trace e)
  | .share e => return (cache, done, share cache trace e)
  | .isZero e => return (cache, done, isZeroUnsafe cache trace e)
  | .num2bits width e => return (cache, done, num2bitsUnsafe cache trace width e)
  | .fpmul w _ a b p' =>
    -- Cut the cache back to the filled prefix: fpmul's own constants are evaluated past its
    -- end, and an entry evaluated early (to `none`) past `done` would otherwise be kept.
    let (cache, trace) ← Ref.fpMulUnsafe (cache.extract 0 done) trace w a b p'
    return (cache, done, trace)

/-- `runStep` on gates `i, i + 1, …` of `circuit`, threading the heap `σ`: `foldlM runStep` over
`circuit.zipIdx` from gate `i` (tail-recursive loop) -/
def runLoopRef [Fact (Nat.Prime p)] (circuit : Circuit) (i : ℕ)
    (acc : ValueCache p × ℕ × Array (ZMod p)) (σ : HashConsSt p) :
    Except String (ValueCache p × ℕ × Array (ZMod p)) :=
  if h : i < circuit.size then
    match (runStepRef acc (circuit[i], i)).run.run σ with
    | (.ok acc, σ) => runLoopRef circuit (i + 1) acc σ
    | (.error e, _) => .error e
  else .ok acc
termination_by circuit.size - i

/--
The expression cache is filled gate by gate, from the trace so far: a gate argument may read the
outputs of earlier gates (`isZero` of a `share`, say). For a circuit made by `ClapM` this always
succeeds, since every gate emits its gate before allocating its outputs (`ClapM.alloc` after
`tell`) -/
def run?Ref [Fact (Nat.Prime p)] (wg : WitnessGenerator p) (inputs : Vector (ZMod p) wg.numInputs) :
    Except String (Array (ZMod p)) :=
  let init := (#[], 0, inputs.toArray.append
    (Array.emptyWithCapacity (traceCapacity wg.circuit 0 0)))
  (runLoopRef wg.circuit 0 init wg.σ).map (·.2.2)

/-- Every step but fpmul's is the same before and after `gateWitness`. -/
theorem runStepRef_eq_runStep [Fact (Nat.Prime p)] (acc : ValueCache p × ℕ × Array (ZMod p))
    (gate : Gate) (i : ℕ) (h : ∀ w k a b p', gate ≠ .fpmul w k a b p') :
    runStepRef acc (gate, i) = runStep acc (gate, i) := by
  cases gate with
  | fpmul w k a b p' => exact absurd rfl (h w k a b p')
  | _ => rfl

end Clap.WitnessGenerator
