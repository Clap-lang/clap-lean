import Clap.Test.SoundComplete.Gates

/-! Checks of the fpmul statements, an exhaustive search for forged quotients and remainders near
the field bound, and the honest block against the witness generator. -/

namespace Clap.Test.SoundComplete.FpMul

open Clap.SoundComplete Clap.Test.SoundComplete HashConsM ConstraintSystem

variable {p : ℕ}

private instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

instance (w k : ℕ) (av bv pv : Vector (ZMod p) k) : Decidable (FpmulHolds w k av bv pv) := by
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

/-- One fpmul gate whose limbs are the inputs, `a` first, then `b`, then `p'`, with its rows. -/
structure Ctx (p : ℕ) where
  w : ℕ
  k : ℕ
  σ : HashConsSt p
  σ' : HashConsSt p
  rows : Array ExprRef
  g : Gate

def mkCtx (p w k : ℕ) : Ctx p :=
  let g := Gate.fpmul w k (Vector.ofFn fun i : Fin k ↦ i.val) (Vector.ofFn fun i ↦ k + i.val)
    (Vector.ofFn fun i ↦ 2 * k + i.val)
  let σ := inputHeap p (3 * k)
  let (rows, σ') := Gates.build g (3 * k) σ
  ⟨w, k, σ, σ', rows, g⟩

/-- The store of the limbs followed by the block `blk`. -/
def storeAt {k : ℕ} (av bv pv : Vector (ZMod p) k) (blk : Array (ZMod p)) : VarStore p :=
  storeOfVals (av.toArray ++ bv.toArray ++ pv.toArray ++ blk)

/-- The rows hold for the block `blk`. -/
def holds (C : Ctx p) {k : ℕ} (av bv pv : Vector (ZMod p) k) (blk : Array (ZMod p)) : Bool :=
  rowsHoldFastB (storeAt av bv pv blk) C.σ' C.rows

/-- Both statements hold at the block `blk`. -/
def statements [Fact p.Prime] (C : Ctx p) {k : ℕ} (av bv pv : Vector (ZMod p) k)
    (blk : Array (ZMod p)) : Bool :=
  let Γ := storeAt av bv pv blk
  gateSoundB Γ C.σ C.σ' (3 * C.k) C.g (valOf Γ C.σ) C.rows &&
    gateCompleteB Γ C.σ C.σ' (3 * C.k) C.g (valOf Γ C.σ) C.rows

/-- The fpmul block with quotient `q` and remainder `r`, every other slot derived from them as an
honest prover would. -/
def witnessWith [Fact p.Prime] (w k : ℕ) (av bv pv q r : Vector (ZMod p) k) : Array (ZMod p) :=
  let t := (List.range (2 * k - 1)).map fun j ↦ mulCoeff av bv j - mulCoeff pv q j - r[j]?.getD 0
  let c := WitnessGenerator.carry w t 0
  let off : ZMod p := ((2 * k - 1 : ℕ) : ZMod p) * 2 ^ (w + 1)
  let lt := ltWitness w k 0 r pv
  limbBits w av ++ limbBits w bv ++ limbBits w pv ++
    ((List.range (2 * k - 1)).map (mulCoeff av bv)).toArray ++ q.toArray ++ limbBits w q ++
    r.toArray ++ limbBits w r ++ t.toArray ++ c.toArray ++
    revBlocks (fun x ↦ (num2bitsLsbPureV (w + Nat.clog 2 (2 * k - 1) + 2) (x + off)).toArray) c ++
    lt.1 ++ lt.2

/-! ### Forged quotients and remainders -/

/-- Over every operand with limbs below `L` and every `q` and `r` with limbs below `2 ^ w`, the rows
hold for exactly the honest `q` and `r` when fpmul's step holds and for none otherwise, and the
honest block passes both statements. -/
def attack [Fact p.Prime] (w k L : ℕ) : Bool :=
  let C := mkCtx p w k
  let R := 2 ^ w
  Opt.foldRange 0 (L ^ (3 * k)) true fun ok m ↦
    let av := limbsOf p L k (m % L ^ k)
    let bv := limbsOf p L k (m / L ^ k % L ^ k)
    let pv := limbsOf p L k (m / L ^ (2 * k))
    let qh := fpMulQ w k av bv pv
    let rh := EvalSt.fpMulPureV w k av bv pv
    let hits := Opt.foldRange 0 (R ^ (2 * k)) 0 fun n qr ↦
      let q := limbsOf p R k (qr % R ^ k)
      let r := limbsOf p R k (qr / R ^ k)
      if holds C av bv pv (witnessWith w k av bv pv q r) then
        n + (if q == qh && r == rh then 1 else 100)
      else n
    ok && hits == (if decide (FpmulHolds w k av bv pv) then 1 else 0) &&
      statements C av bv pv (fpMulWitness w k av bv pv)

-- Just above the field bound `2 ^ (2w + clog₂(2k-1) + 4) ≤ p`, with an out-of-range limb value.
example : attack (p := 257) 2 1 5 = true := by native_decide
example : attack (p := 257) 1 2 3 = true := by native_decide
example : attack (p := 1031) 3 1 8 = true := by native_decide
-- Just below it every row is `1`, so nothing passes and the step rejects too.
example : attack (p := 251) 2 1 4 = true := by native_decide

/-- At the given operands, the honest block passes exactly when fpmul's step holds, and every `q`
and `r` from `cands` fails the rows unless the step holds and they are the honest ones. -/
def attackAt [Fact p.Prime] (w k : ℕ) (A B P : ℕ) (cands : List (ℕ × ℕ)) : Bool :=
  let C := mkCtx p w k
  let av := natToLimbsV p w k A
  let bv := natToLimbsV p w k B
  let pv := natToLimbsV p w k P
  let qh := fpMulQ w k av bv pv
  let rh := EvalSt.fpMulPureV w k av bv pv
  let good := decide (FpmulHolds w k av bv pv)
  holds C av bv pv (fpMulWitness w k av bv pv) == good &&
    statements C av bv pv (fpMulWitness w k av bv pv) &&
    cands.all fun (Q, R) ↦
      let q := natToLimbsV p w k Q
      let r := natToLimbsV p w k R
      (good && q == qh && r == rh) || !holds C av bv pv (witnessWith w k av bv pv q r)

/-- Quotients and remainders that agree with `A·B = P·Q + R` modulo `p` but not over the
integers. -/
def wraps (p w k A B P : ℕ) : List (ℕ × ℕ) :=
  let N := 2 ^ (w * k)
  (List.range N).filterMap fun Q ↦
    let R := (A * B + p * N * p - P * Q) % p
    if R < N then some (Q, R) else none

/-- Every `q` and `r` with `w·k` bits. -/
def allPairs (w k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ (w * k))).flatMap fun Q ↦ (List.range (2 ^ (w * k))).map fun R ↦ (Q, R)

-- At exponent 16 with 65537, every `q`, `r` for one limb, and the mod-`p` forgeries for more.
-- `63·63 ≥ 61·64`, so there the quotient does not fit and nothing passes.
example : attackAt (p := 65537) 6 1 63 63 63 (allPairs 6 1) = true := by native_decide
example : attackAt (p := 65537) 6 1 63 63 61 (allPairs 6 1) = true := by native_decide
example : attackAt (p := 65537) 6 1 63 1 62 (allPairs 6 1) = true := by native_decide
example : attackAt (p := 65537) 5 2 1023 1023 1023 (wraps 65537 5 2 1023 1023 1023) = true := by
  native_decide
example : attackAt (p := 65537) 5 2 1000 999 1000 (wraps 65537 5 2 1000 999 1000) = true := by
  native_decide
example : attackAt (p := 65537) 5 2 777 1001 1003 (wraps 65537 5 2 777 1001 1003) = true := by
  native_decide
example : attackAt (p := 65537) 4 3 4095 4095 4095 (wraps 65537 4 3 4095 4095 4095) = true := by
  native_decide
example : attackAt (p := 65537) 4 3 4095 17 32 (wraps 65537 4 3 4095 17 32) = true := by
  native_decide
-- Each forgery list holds more than the honest pair, so the checks above are not vacuous.
example : [wraps 65537 5 2 1023 1023 1023, wraps 65537 5 2 1000 999 1000,
    wraps 65537 5 2 777 1001 1003, wraps 65537 4 3 4095 4095 4095,
    wraps 65537 4 3 4095 17 32].all (·.length > 1) = true := by native_decide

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

/-! ### The honest block -/

/-- For every operand with limbs below `2 ^ w`, the honest block passes both statements, and the
rows hold exactly when fpmul's step holds. -/
def honest [Fact p.Prime] (w k : ℕ) : Bool :=
  let C := mkCtx p w k
  let R := 2 ^ w
  Opt.foldRange 0 (R ^ (3 * k)) true fun ok m ↦
    let av := limbsOf p R k (m % R ^ k)
    let bv := limbsOf p R k (m / R ^ k % R ^ k)
    let pv := limbsOf p R k (m / R ^ (2 * k))
    let blk := fpMulWitness w k av bv pv
    ok && statements C av bv pv blk &&
      (holds C av bv pv blk == decide (FpmulHolds w k av bv pv))

example : honest (p := 65537) 1 2 = true := by native_decide
example : honest (p := 65537) 2 1 = true := by native_decide
example : honest (p := 65537) 1 3 = true := by native_decide

/-- The honest block passes on `n` sampled operands. -/
def honestSample [Fact p.Prime] (w k n : ℕ) : Bool :=
  let C := mkCtx p w k
  let N := 2 ^ (w * k)
  Opt.foldRange 0 n true fun ok i ↦
    let av := natToLimbsV p w k ((i * 7919 + 13) % N)
    let bv := natToLimbsV p w k ((i * 104729 + 7) % N)
    let pv := natToLimbsV p w k ((i * 15485863 + 1) % N)
    let blk := fpMulWitness w k av bv pv
    ok && statements C av bv pv blk && (holds C av bv pv blk == decide (FpmulHolds w k av bv pv))

example : honestSample (p := 65537) 2 2 60 = true := by native_decide
example : honestSample (p := 65537) 3 3 30 = true := by native_decide

/-- Changing any one slot of the honest block breaks the rows, except an isZero inverse at a limb
where `r` and `p'` agree, and both statements still hold. -/
def mutations [Fact p.Prime] (w k A B P : ℕ) : Bool :=
  let C := mkCtx p w k
  let av := natToLimbsV p w k A
  let bv := natToLimbsV p w k B
  let pv := natToLimbsV p w k P
  let blk := fpMulWitness w k av bv pv
  let rh := EvalSt.fpMulPureV w k av bv pv
  let ltStart := blk.size - (k * (w + 2) + k)
  let free (j : ℕ) : Bool := Opt.foldRange 0 k false fun acc l ↦
    acc || (j == ltStart + l * (w + 2) + w && rh[k - 1 - l]! == pv[k - 1 - l]!)
  holds C av bv pv blk && Opt.foldRange 0 blk.size true fun ok j ↦
    let blk' := blk.set! j (blk[j]! + 1)
    ok && holds C av bv pv blk' == free j && statements C av bv pv blk'

example : mutations (p := 65537) 2 2 13 13 11 = true := by native_decide
example : mutations (p := 65537) 2 2 9 5 11 = true := by native_decide

/-! ### The witness generator writes the honest block -/

/-- The first slot where two arrays differ. -/
def firstMismatch (xs ys : Array (ZMod p)) : Option ℕ :=
  Opt.foldRange 0 (max xs.size ys.size) none fun acc i ↦
    acc <|> if xs[i]? == ys[i]? then none else some i

/-- Where `toWg`'s trace first differs from the limbs followed by `fpMulWitness`. -/
def wgMismatch [Fact p.Prime] (w k A B P : ℕ) : Option ℕ :=
  let C := mkCtx p w k
  let av := natToLimbsV p w k A
  let bv := natToLimbsV p w k B
  let pv := natToLimbsV p w k P
  let ins := av.toArray ++ bv.toArray ++ pv.toArray
  match (Circuit.toWg #[C.g] C.σ (3 * k)).run? ⟨ins, by simp [ins, Circuit.toWg]; omega⟩ with
  | .ok trace => firstMismatch trace (ins ++ fpMulWitness w k av bv pv)
  | .error _ => some 0

example : wgMismatch (p := 65537) 2 2 13 13 11 = none := by native_decide
example : wgMismatch (p := 65537) 3 3 300 200 401 = none := by native_decide
example : wgMismatch (p := 65537) 4 2 143 211 250 = none := by native_decide
example : wgMismatch (p := 65537) 4 1 15 15 1 = none := by native_decide

/-! ### Planted bugs -/

/-- `v` with limbs 0 and 1 swapped. -/
def swap01 {k : ℕ} (v : Vector (ZMod p) k) : Vector (ZMod p) k :=
  Vector.ofFn fun i ↦ if i.val = 0 then v[1]! else if i.val = 1 then v[0]! else v[i]

-- An honest block whose `r` limbs are swapped fails the rows.
example : (let C := mkCtx 65537 2 2
    let av := natToLimbsV 65537 2 2 13
    let bv := natToLimbsV 65537 2 2 13
    let pv := natToLimbsV 65537 2 2 11
    holds C av bv pv (witnessWith 2 2 av bv pv (fpMulQ 2 2 av bv pv)
      (swap01 (EvalSt.fpMulPureV 2 2 av bv pv)))) = false := by native_decide

-- The honest rows hold, but the output slots do not hold the swapped limbs.
example : (let C := mkCtx 65537 2 2
    let av := natToLimbsV 65537 2 2 13
    let bv := natToLimbsV 65537 2 2 13
    let pv := natToLimbsV 65537 2 2 11
    let Γ := storeAt av bv pv (fpMulWitness 2 2 av bv pv)
    let rs := swap01 (EvalSt.fpMulPureV 2 2 av bv pv)
    holds C av bv pv (fpMulWitness 2 2 av bv pv) &&
      (Opt.foldRange 0 2 true fun ok t ↦ ok && (Γ[12 + outputOffset C.g + t]? == some rs[t]!))) =
    false := by native_decide

end Clap.Test.SoundComplete.FpMul
