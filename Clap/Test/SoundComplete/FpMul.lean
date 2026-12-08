import Clap.Test.SoundComplete.Gates

/-! Checks of the fpmul statements, with forged quotients and remainders at small sizes and modulo
`p` just above the field bound, and the honest witness against the witness generator. -/

namespace Clap.Test.SoundComplete.FpMul

open Clap.SoundComplete Clap.Test.SoundComplete HashConsM ConstraintSystem
open WitnessGenerator (toCompPoly polyMult rangeCheckInputs allocRangeCheckedUnsafe
  allocUncheckedUnsafe checkCarryZeroUnsafe checkLtUnsafe)
open EvalSt (limbsVal FpmulHolds)

variable {p : ℕ}

local instance instFactPrime251 : Fact (Nat.Prime 251) := ⟨by norm_num⟩
local instance instFactPrime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩
local instance instFactPrime1031 : Fact (Nat.Prime 1031) := ⟨by norm_num⟩
local instance instFactPrime2053 : Fact (Nat.Prime 2053) := ⟨by norm_num⟩
local instance instFactPrime8209 : Fact (Nat.Prime 8209) := ⟨by norm_num⟩
local instance instFactPrime16411 : Fact (Nat.Prime 16411) := ⟨by norm_num⟩
local instance instFactPrime32771 : Fact (Nat.Prime 32771) := ⟨by norm_num⟩

local instance instDecidableFpmulHolds (w k : ℕ) (av bv pv : Vector (ZMod p) k) :
    Decidable (FpmulHolds w k av bv pv) := by
  unfold FpmulHolds
  infer_instance

/-- The inputs `v0 … v(n-1)` as the first `n` refs. -/
def inputHeap (p n : ℕ) : HashConsSt p :=
  HashConsSt.ofExprs (Array.ofFn fun i : Fin n ↦ (CacheExpr.v i.val : CacheExpr p)) fun i hi ↦ by
    simp at hi
    simp [hi, CacheExpr.wellFormed]

/-- The store that holds `vs[i]` at slot `i`. -/
def storeOfVals (vs : Array (ZMod p)) : VarStore p :=
  Opt.foldRange 0 vs.size ∅ fun Γ i ↦ Γ.insert i vs[i]!

/-- Number `m` written in `k` digits of base `L`, the lowest first, as field elements. -/
def limbsOf (p L k m : ℕ) : Vector (ZMod p) k :=
  Vector.ofFn fun i : Fin k ↦ ((m / L ^ i.val % L : ℕ) : ZMod p)

/-- The `k` refs from `n`. -/
def refsFrom (k n : ℕ) : Vector ExprRef k :=
  Vector.ofFn fun i ↦ n + i.val

/-- One fpmul gate built on a heap with its slots from `s`, and its rows. -/
structure Ctx (p : ℕ) where
  w : ℕ
  k : ℕ
  a : Vector ExprRef k
  b : Vector ExprRef k
  p' : Vector ExprRef k
  s : ℕ
  σ : HashConsSt p
  σ' : HashConsSt p
  rows : Array ExprRef

/-- The gate of the context. -/
def Ctx.g (C : Ctx p) : Gate :=
  .fpmul C.w C.k C.a C.b C.p'

/-- The fpmul gate with limbs `a`, `b` and `p'`, built on `σ` with its slots from `s`. -/
def mkCtxAt (w k : ℕ) (a b p' : Vector ExprRef k) (s : ℕ) (σ : HashConsSt p) : Ctx p :=
  let r := Gates.build (.fpmul w k a b p') s σ
  ⟨w, k, a, b, p', s, σ, r.2, r.1⟩

/-- The fpmul gate whose limbs are the inputs, `a` first, then `b`, then `p'`, with its slots after
them. -/
def mkCtx (p w k : ℕ) : Ctx p :=
  mkCtxAt w k (refsFrom k 0) (refsFrom k k) (refsFrom k (2 * k)) (3 * k) (inputHeap p (3 * k))

/-- The store with the inputs `ins` from slot 0 and the witness `wit` from the gate's slots. -/
def storeAt (C : Ctx p) (ins wit : Array (ZMod p)) : VarStore p :=
  Opt.foldIdx wit (storeOfVals ins) fun Γ v j ↦ Γ.insert (C.s + j) v

/-- The value of each ref under the inputs `ins`. -/
def valIn (C : Ctx p) (ins : Array (ZMod p)) : ExprRef → ZMod p :=
  valOf (storeOfVals ins) C.σ

/-- The values of the limbs `v` under the inputs `ins`. -/
def limbVals (C : Ctx p) (ins : Array (ZMod p)) (v : Vector ExprRef C.k) : Vector (ZMod p) C.k :=
  Vector.ofFn fun i ↦ valIn C ins v[i]

/-- fpmul's step holds under the inputs `ins`. -/
def good (C : Ctx p) (ins : Array (ZMod p)) : Bool :=
  decide (FpmulHolds C.w C.k (limbVals C ins C.a) (limbVals C ins C.b) (limbVals C ins C.p'))

/-- The rows hold for the witness `wit`. -/
def holds (C : Ctx p) (ins wit : Array (ZMod p)) : Bool :=
  rowsHoldFastB (storeAt C ins wit) C.σ' C.rows

/-- Both statements hold at the witness `wit`. -/
def statements [Fact p.Prime] (C : Ctx p) (ins wit : Array (ZMod p)) : Bool :=
  let Γ := storeAt C ins wit
  gateSoundB Γ C.σ C.σ' C.s C.g (valOf Γ C.σ) C.rows &&
    gateCompleteB Γ C.σ C.σ' C.s C.g (valOf Γ C.σ) C.rows

/-- The fpmul witness with quotient `q` and remainder `r`, every other slot derived from them as an
honest prover would. -/
def witnessWith [Fact p.Prime] (C : Ctx p) (ins : Array (ZMod p)) (q r : Vector (ZMod p) C.k) :
    Array (ZMod p) :=
  let cache := valCache (valIn C ins) (argsEnd C.g)
  let pv := limbVals C ins C.p'
  let trace := rangeCheckInputs cache #[] C.w C.a C.b C.p'
  let (ab, trace) := polyMult cache trace C.a C.b
  let trace := allocRangeCheckedUnsafe trace C.w q
  let trace := allocRangeCheckedUnsafe trace C.w r
  let t := ab - toCompPoly pv * toCompPoly q - toCompPoly r
  let t_vec := Vector.ofFn fun i : Fin (2 * C.k - 1) ↦ t.coeff i
  let trace := allocUncheckedUnsafe trace t_vec
  let trace := checkCarryZeroUnsafe trace C.w t_vec
  checkLtUnsafe trace C.w r pv

/-- The honest witness under the inputs `ins`. -/
def honestWitness [Fact p.Prime] (C : Ctx p) (ins : Array (ZMod p)) : Array (ZMod p) :=
  gateWitness C.g (valIn C ins)

/-- The honest quotient limbs. -/
def honestQ (C : Ctx p) (ins : Array (ZMod p)) : Vector (ZMod p) C.k :=
  natToLimbsV p C.w C.k (limbsVal C.w (limbVals C ins C.a) * limbsVal C.w (limbVals C ins C.b) /
    limbsVal C.w (limbVals C ins C.p'))

/-- The honest remainder limbs. -/
def honestR (C : Ctx p) (ins : Array (ZMod p)) : Vector (ZMod p) C.k :=
  EvalSt.fpMulPureV C.w C.k (limbVals C ins C.a) (limbVals C ins C.b) (limbVals C ins C.p')

/-- The limbs of `A`, `B` and `P`, each in `k` limbs of `w` bits. -/
def limbIns (p w k A B P : ℕ) : Array (ZMod p) :=
  (natToLimbsV p w k A).toArray ++ (natToLimbsV p w k B).toArray ++ (natToLimbsV p w k P).toArray

/-- Operand triple number `m`, each operand in `k` digits of base `L`. -/
def insOf (p L k m : ℕ) : Array (ZMod p) :=
  (limbsOf p L k (m % L ^ k)).toArray ++ (limbsOf p L k (m / L ^ k % L ^ k)).toArray ++
    (limbsOf p L k (m / L ^ (2 * k))).toArray

/-! ### Forged quotients and remainders -/

/-- At the inputs `ins`, the honest witness passes exactly when fpmul's step holds, `witnessWith`
rebuilds it, and every `(Q, R)` from `cands` fails the rows unless the step holds and it is the
honest pair. -/
def attackAt [Fact p.Prime] (C : Ctx p) (ins : Array (ZMod p)) (cands : Array (ℕ × ℕ)) : Bool :=
  let qh := honestQ C ins
  let rh := honestR C ins
  let hw := honestWitness C ins
  let ok := good C ins
  holds C ins hw == ok && statements C ins hw && witnessWith C ins qh rh == hw &&
    Opt.foldIdx cands true fun acc qr _ ↦
      let q := natToLimbsV p C.w C.k qr.1
      let r := natToLimbsV p C.w C.k qr.2
      acc && ((ok && q == qh && r == rh) || !holds C ins (witnessWith C ins q r))

/-- Over every operand with limbs below `L` and every `q` and `r` with limbs below `2 ^ w`, the rows
hold for exactly the honest `q` and `r` when fpmul's step holds and for none otherwise, and the
honest witness passes both statements. -/
def attack [Fact p.Prime] (w k L : ℕ) : Bool :=
  let C := mkCtx p w k
  let R := 2 ^ w
  Opt.foldRange 0 (L ^ (3 * k)) true fun ok m ↦
    let ins := insOf p L k m
    let qh := honestQ C ins
    let rh := honestR C ins
    let hits := Opt.foldRange 0 (R ^ (2 * k)) 0 fun n qr ↦
      let q := limbsOf p R C.k (qr % R ^ k)
      let r := limbsOf p R C.k (qr / R ^ k)
      if holds C ins (witnessWith C ins q r) then
        n + (if q == qh && r == rh then 1 else 100)
      else n
    ok && hits == (if good C ins then 1 else 0) && statements C ins (honestWitness C ins)

-- Just above the field bound, with the limb value `2 ^ w` out of range. There `2 ^ (2wk) < p`, so
-- no product wraps modulo `p`.
example : attack (p := 257) 2 1 5 = true := by native_decide
-- Just below it every row is `1`, so nothing passes and the step rejects too.
example : attack (p := 251) 2 1 4 = true := by native_decide

/-- Every pair `(Q, R)` of `w·k`-bit numbers with `A·B ≡ P·Q + R` modulo `p`, which includes the
honest pair when its quotient fits. -/
def wraps (p w k A B P : ℕ) : Array (ℕ × ℕ) :=
  let N := 2 ^ (w * k)
  Opt.foldRange 0 N #[] fun acc Q ↦
    let R := (A * B + p * N * p - P * Q) % p
    if R < N then acc.push (Q, R) else acc

/-- `p` meets the field bound at `(w, k)` while products wrap modulo `p`, and at each sample
`attackAt` passes on more than one candidate. -/
def nearBound [Fact p.Prime] (w k : ℕ) (samples : Array (ℕ × ℕ × ℕ)) : Bool :=
  let C := mkCtx p w k
  decide (2 ^ (2 * w + Nat.clog 2 (2 * k - 1) + 4) ≤ p) && decide (p < 2 ^ (2 * w * k)) &&
    Opt.foldIdx samples true fun ok abp _ ↦
      let cands := wraps p w k abp.1 abp.2.1 abp.2.2
      ok && decide (1 < cands.size) && attackAt C (limbIns p w k abp.1 abp.2.1 abp.2.2) cands

-- Just above the field bound, where `2 ^ (2wk) > p` and products wrap modulo `p`.
example : nearBound (p := 2053) 2 3 #[(63, 63, 63), (38, 63, 42), (63, 62, 61)] = true := by
  native_decide
example : nearBound (p := 8209) 3 3 #[(511, 511, 511), (325, 365, 460), (511, 510, 509)] =
    true := by native_decide
example : nearBound (p := 16411) 4 2 #[(255, 255, 255), (162, 182, 230), (255, 254, 253)] =
    true := by native_decide
example : nearBound (p := 32771) 4 3
    #[(4095, 4095, 4095), (2606, 2925, 3686), (4095, 4094, 4093)] = true := by native_decide
example : nearBound (p := 1031) 1 6 #[(63, 63, 63), (40, 45, 57), (63, 62, 61)] = true := by
  native_decide
-- At 65537 the field bound's exponent is 16 at (5, 2) and 15 at (4, 3).
example : nearBound (p := 65537) 5 2
    #[(1023, 1023, 1023), (1000, 999, 1000), (777, 1001, 1003)] = true := by native_decide
example : nearBound (p := 65537) 4 3 #[(4095, 4095, 4095), (4095, 17, 32)] = true := by
  native_decide

/-! ### Edge cases -/

/-- Every row has value `v` under every store. -/
def allRowsAre (C : Ctx p) (v : ZMod p) : Bool :=
  0 < C.rows.size &&
    Opt.foldRange 0 C.rows.size true fun ok i ↦ ok && ([∅, C.σ'|C.rows[i]!] == some v)

-- The field bound fails at exponent 18, so every row is the false row `1`.
example : allRowsAre (mkCtx 65537 7 1) 1 = true := by native_decide
example : allRowsAre (mkCtx 65537 6 2) 1 = true := by native_decide
-- With no limbs the single row is `0 - 1`, and the step asks for `0 < 0`.
example : (mkCtx 65537 2 0).rows.size = 1 ∧ allRowsAre (mkCtx 65537 2 0) (-1) = true := by
  native_decide

/-! ### The honest witness -/

/-- At the inputs `ins`, the honest witness passes both statements, and the rows hold exactly when
fpmul's step holds. -/
def honestAt [Fact p.Prime] (C : Ctx p) (ins : Array (ZMod p)) : Bool :=
  let wit := honestWitness C ins
  statements C ins wit && (holds C ins wit == good C ins)

/-- For every operand with limbs below `2 ^ w`, the honest witness passes. -/
def honest [Fact p.Prime] (w k : ℕ) : Bool :=
  let C := mkCtx p w k
  Opt.foldRange 0 ((2 ^ w) ^ (3 * k)) true fun ok m ↦ ok && honestAt C (insOf p (2 ^ w) k m)

example : honest (p := 65537) 1 2 = true := by native_decide
example : honest (p := 65537) 2 1 = true := by native_decide
example : honest (p := 65537) 1 3 = true := by native_decide

/-- The honest witness passes on `n` sampled operands of `C`, whose limbs are the inputs. -/
def honestSampleAt [Fact p.Prime] (C : Ctx p) (n : ℕ) : Bool :=
  let N := 2 ^ (C.w * C.k)
  Opt.foldRange 0 n true fun ok i ↦
    ok && honestAt C (limbIns p C.w C.k ((i * 7919 + 13) % N) ((i * 104729 + 7) % N)
      ((i * 15485863 + 1) % N))

/-- The honest witness passes on `n` sampled operands. -/
def honestSample [Fact p.Prime] (w k n : ℕ) : Bool :=
  honestSampleAt (mkCtx p w k) n

example : honestSample (p := 65537) 2 2 60 = true := by native_decide
example : honestSample (p := 65537) 3 3 30 = true := by native_decide

/-- Changing any one slot of the honest witness breaks the rows, except an isZero inverse at a limb
where `r` and `p'` agree, and both statements still hold. -/
def mutationsAt [Fact p.Prime] (C : Ctx p) (ins : Array (ZMod p)) : Bool :=
  let wit := honestWitness C ins
  let rh := honestR C ins
  let pv := limbVals C ins C.p'
  let ltStart := wit.size - (C.k * (C.w + 2) + C.k)
  let free (j : ℕ) : Bool := Opt.foldRange 0 C.k false fun acc l ↦
    acc || (j == ltStart + l * (C.w + 2) + C.w && rh[C.k - 1 - l]! == pv[C.k - 1 - l]!)
  holds C ins wit && Opt.foldRange 0 wit.size true fun ok j ↦
    let wit' := wit.set! j (wit[j]! + 1)
    ok && holds C ins wit' == free j && statements C ins wit'

/-- `mutationsAt` on the limbs of `A`, `B` and `P`. -/
def mutations [Fact p.Prime] (w k A B P : ℕ) : Bool :=
  mutationsAt (mkCtx p w k) (limbIns p w k A B P)

example : mutations (p := 65537) 2 2 13 13 11 = true := by native_decide
example : mutations (p := 65537) 2 2 9 5 11 = true := by native_decide
-- `r = (0, 2)` agrees with `p' = (3, 2)` at the top limb, and `r = (3, 1)` at the low limb.
example : mutations (p := 65537) 2 2 2 4 11 = true := by native_decide
example : mutations (p := 65537) 2 2 7 1 11 = true := by native_decide

/-! ### Other operand shapes -/

/-- Every `q` and `r` with limbs below `2 ^ w`, as numbers. -/
def allPairsOf (C : Ctx p) : Array (ℕ × ℕ) :=
  let N := 2 ^ (C.w * C.k)
  Opt.foldRange 0 (N * N) #[] fun acc i ↦ acc.push (i / N, i % N)

/-- fpmul at `(2, 2)` that squares the inputs `0` and `1` modulo the inputs `2` and `3`. -/
def squareCtx (p : ℕ) : Ctx p :=
  mkCtxAt 2 2 (refsFrom 2 0) (refsFrom 2 0) (refsFrom 2 2) 4 (inputHeap p 4)

/-- The limbs of `A` and `P`, the inputs of `squareCtx`. -/
def squareIns (p A P : ℕ) : Array (ZMod p) :=
  (natToLimbsV p 2 2 A).toArray ++ (natToLimbsV p 2 2 P).toArray

/-- The second of two copies of `mkCtx p 2 2` on one heap, with the first one's slots free. -/
def twiceCtx (p : ℕ) : Ctx p :=
  let C := mkCtx p 2 2
  mkCtxAt 2 2 (refsFrom 2 0) (refsFrom 2 2) (refsFrom 2 4) (C.s + gateSlots C.g) C.σ'

-- Squaring, as `fpSquareN` does, at every `A` and `P` below `16`.
example : (let C := squareCtx 65537
    Opt.foldRange 0 256 true fun ok m ↦ ok && honestAt C (squareIns 65537 (m % 16) (m / 16))) =
    true := by native_decide
-- Only the honest `q` and `r` pass the squaring, and none when its step fails.
example : (let C := squareCtx 65537
    attackAt C (squareIns 65537 13 11) (allPairsOf C) &&
      attackAt C (squareIns 65537 3 15) (allPairsOf C) &&
      attackAt C (squareIns 65537 15 7) (allPairsOf C)) = true := by native_decide
-- The second of two copies on one heap, with the first one's slots free.
example : honestSampleAt (twiceCtx 65537) 60 = true := by native_decide
example : (let C := twiceCtx 65537
    attackAt C (limbIns 65537 2 2 13 13 11) (allPairsOf C) &&
      attackAt C (limbIns 65537 2 2 15 15 1) (allPairsOf C)) = true := by native_decide

/-! ### The witness generator writes the honest witness -/

/-- The first slot where two arrays differ. -/
def firstMismatch (xs ys : Array (ZMod p)) : Option ℕ :=
  Opt.foldRange 0 (max xs.size ys.size) none fun acc i ↦
    acc <|> if xs[i]? == ys[i]? then none else some i

/-- Where `toWg`'s trace for `gates` on `σ` with the inputs `ins` first differs from `expected`. -/
def wgMismatchOn [Fact p.Prime] (gates : Array Gate) (σ : HashConsSt p)
    (ins expected : Array (ZMod p)) : Option ℕ :=
  let wg := Circuit.toWg gates σ ins.size
  if h : ins.size = wg.numInputs then
    match wg.run? ⟨ins, h⟩ with
    | .ok trace => firstMismatch trace expected
    | .error _ => some 0
  else some 0

/-- Where `toWg`'s trace first differs from the limbs followed by the gate's witness. -/
def wgMismatch [Fact p.Prime] (w k A B P : ℕ) : Option ℕ :=
  let C := mkCtx p w k
  let ins := limbIns p w k A B P
  wgMismatchOn #[C.g] C.σ ins (ins ++ honestWitness C ins)

example : wgMismatch (p := 65537) 2 2 13 13 11 = none := by native_decide
example : wgMismatch (p := 65537) 3 3 300 200 401 = none := by native_decide
example : wgMismatch (p := 65537) 4 2 143 211 250 = none := by native_decide
example : wgMismatch (p := 65537) 4 1 15 15 1 = none := by native_decide
-- Squaring, and two copies of one gate.
example : (let C := squareCtx 65537
    let ins := squareIns 65537 13 11
    wgMismatchOn #[C.g] C.σ ins (ins ++ honestWitness C ins)) = none := by native_decide
example : (let C := mkCtx 65537 2 2
    let ins := limbIns 65537 2 2 13 13 11
    let W := honestWitness C ins
    wgMismatchOn #[C.g, C.g] C.σ ins (ins ++ W ++ W)) = none := by native_decide

/-! ### Planted bugs -/

/-- `v` with limbs 0 and 1 swapped. -/
def swap01 {k : ℕ} (v : Vector (ZMod p) k) : Vector (ZMod p) k :=
  Vector.ofFn fun i ↦ if i.val = 0 then v[1]! else if i.val = 1 then v[0]! else v[i]

/-- The output slots of the honest witness hold `rs`. -/
def outputsAre [Fact p.Prime] (C : Ctx p) (ins : Array (ZMod p)) (rs : Vector (ZMod p) C.k) :
    Bool :=
  let Γ := storeAt C ins (honestWitness C ins)
  Opt.foldRange 0 C.k true fun ok t ↦ ok && (Γ[C.s + outputOffset C.g + t]? == some rs[t]!)

-- An honest witness whose `r` limbs are swapped fails the rows.
example : (let C := mkCtx 65537 2 2
    let ins := limbIns 65537 2 2 13 13 11
    holds C ins (witnessWith C ins (honestQ C ins) (swap01 (honestR C ins)))) = false := by
  native_decide
-- The honest rows hold, but the output slots do not hold the swapped limbs.
example : (let C := mkCtx 65537 2 2
    let ins := limbIns 65537 2 2 13 13 11
    holds C ins (honestWitness C ins) && outputsAre C ins (swap01 (honestR C ins))) = false := by
  native_decide
-- They hold the honest limbs.
example : (let C := mkCtx 65537 2 2
    let ins := limbIns 65537 2 2 13 13 11
    holds C ins (honestWitness C ins) && outputsAre C ins (honestR C ins)) = true := by
  native_decide

end Clap.Test.SoundComplete.FpMul
