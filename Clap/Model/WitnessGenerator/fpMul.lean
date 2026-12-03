import Clap.Model.Expr
import Clap.Model.HashCons.Eval
import Clap.Model.WitnessGenerator.isZero
import Clap.Model.WitnessGenerator.num2bits

import CompPoly.Univariate.Basic

namespace Clap.WitnessGenerator

section FpMulImplementation

open CompPoly

variable {p : ℕ} {var : Type}

instance {p : ℕ} [p.AtLeastTwo] : Fact (1 < p) := ⟨by grind [cases Nat.AtLeastTwo]⟩

def toCompPoly {p k : ℕ} [p.AtLeastTwo] (vec : Vector (ZMod p) k) : CPolynomial (ZMod p) :=
  List.foldr (fun i poly ↦ poly + CPolynomial.C (vec[i]) * CPolynomial.X (R := ZMod p) ^ i.1) 0 (List.finRange k)

def rangeCheckVec
  {k}
  (cache : ValueCache p) (trace : Array (ZMod p))
  (width : ℕ) (vec : Vector ExprRef k)
: Array (ZMod p) :=
  vec.foldr (fun e trace ↦ num2bitsUnsafe cache trace width e) trace

def rangeCheckInputs
  {k}
  (cache : ValueCache p)
  (trace : Array (ZMod p))
  (width : ℕ)
  (a b p' : Vector ExprRef k)
: Array (ZMod p) :=
  let trace := rangeCheckVec cache trace width a
  let trace := rangeCheckVec cache trace width b
  let trace := rangeCheckVec cache trace width p'
  trace

def carry [Fact (Nat.Prime p)] (w : ℕ) : List (ZMod p) → ZMod p → List (ZMod p)
| l :: l' :: ls, c => let c' : ZMod p := (l + c) / (2 ^ w); c' :: carry w (l' :: ls) c'
| _ :: []      , _ => []
| []           , _ => []

def checkCarryZeroUnsafe {k : ℕ} [Fact (Nat.Prime p)]
  (trace : Array (ZMod p)) (w : ℕ) (t : Vector (ZMod p) k)
: Array (ZMod p) :=
  let carry : List (ZMod p) := carry w t.toList 0
  let trace := trace ++ carry
  let carry_constants : List (ZMod p) := carry.map (· + (2 ^ (w + 1) * k))
  carry_constants.foldr (init := trace) fun c trace ↦
    trace ++ (num2bitsLsbPureV (w + Nat.clog 2 k + 2) c).toArray

/-- `ConstraintSystem.check_lt_impl`'s trace: per limb its num2bits bits and isZero values, then,
after the last limb, the shared flags `isLt'` collected in `shares`. -/
def check_lt_wg' {k : ℕ}
  (trace : Array (ZMod p)) (w : ℕ)
  (isLt : ZMod p)
  (t₀ : Vector (ZMod p) k) (t₁ : Vector (ZMod p) k)
  (shares : Array (ZMod p))
: Array (ZMod p) :=
  match k with
  | .zero => trace ++ shares
  | .succ k =>
    let tδ := t₀[Fin.last k] - t₁[Fin.last k]
    let x := (1 - isLt) * (tδ + ((2 ^ w : ZMod p) - 1))
    let trace := trace ++ (num2bitsLsbPureV w x).toArray

    let isZero : ZMod p := if tδ = 0 then 1 else 0
    let trace := trace ++ #[tδ⁻¹, isZero]

    let isLt' := isLt + (1 - isZero) - isLt * (1 - isZero)
    let shares := shares.push isLt'

    check_lt_wg' trace w isLt' (Vector.ofFn (fun i ↦ t₀[(i.castSucc)]))
      (Vector.ofFn (fun i ↦ t₁[(i.castSucc)])) shares


def checkLtUnsafe {k : ℕ}
  (trace : Array (ZMod p))
  (w : ℕ) (t₀ : Vector (ZMod p) k) (t₁ : Vector (ZMod p) k)
: Array (ZMod p) :=
  check_lt_wg' trace w 0 t₀ t₁ #[]

instance {p : ℕ} [prime : Fact (Nat.Prime p)] : p.AtLeastTwo := ⟨Nat.Prime.two_le prime.out⟩

def polyMult
  [p.AtLeastTwo]
  {k}
  (cache : ValueCache p) (trace : Array (ZMod p))
  (a b : Vector ExprRef k)
: CPolynomial (ZMod p) × Array (ZMod p) :=
  let ab := toCompPoly (a.map (cache[·]!.get!)) * toCompPoly (b.map (cache[·]!.get!))
  let ab_trace := Array.range (2 * k -1) |>.map ab.coeff
  (ab, trace ++ ab_trace)

def allocUncheckedUnsafe
  {k : ℕ}
  (trace : Array (ZMod p))
  (values : Vector (ZMod p) k)
: Array (ZMod p) :=
  trace ++ values.toArray

def allocRangeCheckedUnsafe
  {k : ℕ}
  (trace : Array (ZMod p))
  (width : ℕ)
  (values : Vector (ZMod p) k)
: Array (ZMod p) :=
  let trace := allocUncheckedUnsafe trace values
  values.foldr (fun v trace ↦ trace ++ (num2bitsLsbPureV width v).toArray) trace


def fpMulUnsafe {k : ℕ} [Fact (Nat.Prime p)]
  (cache : ValueCache p) (trace : Array (ZMod p))
  (width : ℕ) (a b p' : Vector ExprRef k)
: Array (ZMod p) :=
  let trace := rangeCheckInputs cache trace width a b p'

  let (ab, trace) := polyMult cache trace a b

  let a_val : ℕ := ∑ i : Fin k, cache[a[i]]!.get!.val * (2 ^ width) ^ i.1
  let b_val : ℕ := ∑ i : Fin k, cache[b[i]]!.get!.val * (2 ^ width) ^ i.1
  let p_val : ℕ := ∑ i : Fin k, cache[p'[i]]!.get!.val * (2 ^ width) ^ i.1
  let q_val : ℕ := (a_val * b_val) / p_val
  let r_val : ℕ := (a_val * b_val) % p_val

  let q_vec := natToLimbsV (p := p) width k q_val
  let trace := allocRangeCheckedUnsafe trace width q_vec

  let r_vec := natToLimbsV (p := p) width k r_val
  let trace := allocRangeCheckedUnsafe trace width r_vec

  let t := ab - toCompPoly (p'.map (cache[·]!.get!)) * toCompPoly q_vec - toCompPoly r_vec
  let t_vec := Vector.range (2 * k - 1) |>.map t.coeff
  let trace := allocUncheckedUnsafe trace t_vec

  let trace := checkCarryZeroUnsafe trace width t_vec

  checkLtUnsafe trace width r_vec (p'.map (cache[·]!.get!))

end FpMulImplementation

namespace fpMul

def trace_capacity (k width: ℕ) : ℕ :=
  3 * k * num2bits.trace_capacity width +
  (2 * k - 1) + k * (num2bits.trace_capacity width + 1) +
  k * (num2bits.trace_capacity width + 1) +
  (2 * k - 1) +
  (2 * k - 1 - 1) +
  (2 * k - 1 - 1) * num2bits.trace_capacity (width + Nat.clog 2 (2 * k - 1) + 2) +
  k * (num2bits.trace_capacity width + isZero.trace_capacity + 1)

@[simp, grind =]
lemma rangeCheckVec_trace_size
  {p} {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width}
  {vec : Vector ExprRef k}
:
  (rangeCheckVec cache trace width vec).size = trace.size + k*num2bits.trace_capacity width
:= by
  simp [rangeCheckVec]
  induction' k with k ih generalizing trace
  . have : vec = #v[] := by grind
    simp [this]
  . have := Vector.push_pop_back vec
    rewrite [←this]
    simp
    rewrite [ih]
    grind

@[simp, grind =]
lemma rangeCheckInputs_trace_size
  {p} {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width}
  {a b p' : Vector ExprRef k}
:
  (rangeCheckInputs cache trace width a b p').size = trace.size + 3*k*num2bits.trace_capacity width
:= by
  grind [rangeCheckInputs]

@[simp, grind=]
lemma allocUncheckedUnsafe_trace_size
  {p} {k}
  {trace : Array (ZMod p)}
  {values : Vector (ZMod p) k}
:
  (allocUncheckedUnsafe trace values).size = trace.size + k
:= by
  grind [allocUncheckedUnsafe]

@[simp, grind=]
lemma allocRangeCheckedUnsafe_trace_size
  {p} {k}
  {trace : Array (ZMod p)}
  {width}
  {values : Vector (ZMod p) k}
:
  (allocRangeCheckedUnsafe trace width values).size =
    trace.size + k*(num2bits.trace_capacity width + 1)
:= by
  have h_foldr : ∀ (vs : List (ZMod p)) (tr : Array (ZMod p)),
      (vs.foldr (fun v trace ↦ trace ++ (num2bitsLsbPureV width v).toArray) tr).size =
      tr.size + vs.length * num2bits.trace_capacity width := by
    intro vs tr
    induction vs with
    | nil => simp
    | cons v vs ih => simp [ih, num2bits.trace_capacity]; ring
  simp only [allocRangeCheckedUnsafe, ← Vector.foldr_toList, h_foldr,
    allocUncheckedUnsafe_trace_size, Vector.length_toList]
  ring

@[simp, grind =]
lemma carry_length
  {p} [Fact p.Prime]
  {width : ℕ}
  {l : List (ZMod p)}
  {c : ZMod p}
:
  (carry width l c).length = l.length - 1
:= by
  fun_induction carry
  . grind
  . grind
  . grind

@[simp, grind =]
lemma checkCarryZeroUnsafe_trace_size
  {p} [Fact p.Prime] {k}
  {trace : Array (ZMod p)}
  {width}
  {t : Vector (ZMod p) k}
:
  (checkCarryZeroUnsafe trace width t).size =
  trace.size +
    (k-1) +
    (k-1) * (
      num2bits.trace_capacity (width + Nat.clog 2 k + 2)
    )
:= by
  have h_foldr : ∀ (cs : List (ZMod p)) (tr : Array (ZMod p)),
      (cs.foldr (init := tr) fun c trace ↦
        trace ++ (num2bitsLsbPureV (width + Nat.clog 2 k + 2) c).toArray).size =
      tr.size + cs.length * num2bits.trace_capacity (width + Nat.clog 2 k + 2) := by
    intro cs tr
    induction cs with
    | nil => simp
    | cons c cs ih => simp [ih, num2bits.trace_capacity]; ring
  have h_app : (trace ++ carry width t.toList 0).size = trace.size + (k - 1) := by
    rw [← Array.length_toList, Array.toList_appendList, List.length_append, Array.length_toList,
      carry_length, Vector.length_toList]
  simp only [checkCarryZeroUnsafe, h_foldr, List.length_map, h_app, carry_length,
    Vector.length_toList]

@[simp, grind =]
lemma check_lt_wg'_trace_size
  {p} {k}
  {trace : Array (ZMod p)}
  {width}
  {isLt : ZMod p}
  {t1 t2 : Vector (ZMod p) k}
  {shares : Array (ZMod p)}
:
  (check_lt_wg' trace width isLt t1 t2 shares).size =
  trace.size + k*(num2bits.trace_capacity width + isZero.trace_capacity) + shares.size + k
:= by
  induction' k with k ih generalizing trace width isLt shares
  . unfold check_lt_wg'
    simp
  . unfold check_lt_wg'
    simp only
    rewrite [ih]
    simp [num2bits.trace_capacity, isZero.trace_capacity]
    ring

@[simp, grind =]
lemma checkLtUnsafe_trace_size
  {p} {k}
  {trace : Array (ZMod p)}
  {width}
  {t1 t2 : Vector (ZMod p) k}
:
  (checkLtUnsafe trace width t1 t2).size =
  trace.size + k*(num2bits.trace_capacity width + isZero.trace_capacity + 1)
:= by
  simp [checkLtUnsafe]
  ring

@[simp, grind =]
lemma polyMult_size
  {p} [Fact p.Prime] {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {a b : Vector ExprRef k}
:
  (polyMult cache trace a b).2.size =
  trace.size + (2*k - 1)
:= by
  simp [polyMult]

@[simp, grind =]
lemma trace_size_eq
  {p} [Fact p.Prime] {k}
  {cache : ValueCache p}
  {trace : Array (ZMod p)}
  {width : ℕ}
  (a b p' : Vector ExprRef k)
:
  (fpMulUnsafe cache trace width a b p').size = trace.size + trace_capacity k width
:= by
  simp [fpMulUnsafe, trace_capacity]
  grind

end Clap.WitnessGenerator.fpMul
