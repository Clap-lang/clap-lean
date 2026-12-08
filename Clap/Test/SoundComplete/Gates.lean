import Clap.Test.SoundComplete.Mirror

/-! Exhaustive checks of the eq0, share, isZero and num2bits statements at small primes. -/

namespace Clap.Test.SoundComplete.Gates

open Clap.SoundComplete Clap.Test.SoundComplete HashConsM ConstraintSystem
open EvalSt (stepConstraint)

variable {p : ℕ}

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

attribute [local instance] instDecidableStepConstraint

/-- The rows and heap of `g`'s builder, run from `σ` with its slots from `s`. -/
def build (g : Gate) (s : ℕ) (σ : HashConsSt p) : Array ExprRef × HashConsSt p :=
  match g with
  | .eq0 e => let ((rows, _), σ') := (ConstraintSystem.eq0 #[] s e).run σ; (rows, σ')
  | .share e => let ((_, rows, _), σ') := (ConstraintSystem.share #[] s e).run σ; (rows, σ')
  | .isZero e => let ((_, rows, _), σ') := (ConstraintSystem.isZero #[] s e).run σ; (rows, σ')
  | .num2bits w e =>
    let ((_, rows, _), σ') := (ConstraintSystem.num2bits #[] s w e).run σ; (rows, σ')
  | .fpmul w k a b p' =>
    let ((_, rows, _), σ') := (ConstraintSystem.fpMul #[] s w k a b p').run σ; (rows, σ')

/-- Both statements of `g` on every assignment of `n` slots, with the gate's slots from `s`. -/
def run [Fact p.Prime] (g : Gate) (n s : ℕ) (σ : HashConsSt p) : Bool × ℕ × ℕ :=
  let (rows, σ') := build g s σ
  checkGate n s σ σ' g rows

/-- The second of two copies of `g` on one heap, the first with its slots from `s₀`. -/
def runTwice [Fact p.Prime] (g : Gate) (n s₀ : ℕ) (σ : HashConsSt p) : Bool × ℕ × ℕ :=
  let σ₁ := (build g s₀ σ).2
  let s := s₀ + gateSlots g
  let (rows, σ') := build g s σ₁
  checkGate n s σ₁ σ' g rows

/-- The operand is the input `v0`. -/
def varHeap (p : ℕ) : HashConsSt p := HashConsSt.ofExprs #[.v 0] fun i hi ↦ by
  obtain rfl : i = 0 := by simpa using hi
  simp [CacheExpr.wellFormed]
/-- The operand is the constant 0. -/
def constHeap (p : ℕ) : HashConsSt p := HashConsSt.ofExprs #[.c 0] fun i hi ↦ by
  obtain rfl : i = 0 := by simpa using hi
  simp [CacheExpr.wellFormed]
/-- The operand is `v0·v1 + 3`, at ref 4. -/
def compHeap (p : ℕ) : HashConsSt p :=
  HashConsSt.ofExprs #[.v 0, .v 1, .binary_op 0 1 .mul, .c 3, .binary_op 2 3 .add] fun i hi ↦ by
    have : i < 5 := by simpa using hi
    interval_cases i <;> simp [CacheExpr.wellFormed]

/-! ### The operand is an input, with exact counts of satisfying assignments -/

-- The eq0 row holds only at `v0 = 0`.
example : run (p := 2) (.eq0 0) 1 1 (varHeap 2) = (true, 1, 1) := by native_decide
example : run (p := 7) (.eq0 0) 1 1 (varHeap 7) = (true, 1, 1) := by native_decide
example : run (p := 13) (.eq0 0) 1 1 (varHeap 13) = (true, 1, 1) := by native_decide

-- Share has one witness per operand value.
example : run (p := 2) (.share 0) 2 1 (varHeap 2) = (true, 2, 2) := by native_decide
example : run (p := 7) (.share 0) 2 1 (varHeap 7) = (true, 7, 7) := by native_decide
example : run (p := 13) (.share 0) 2 1 (varHeap 13) = (true, 13, 13) := by native_decide

-- IsZero has `p` witnesses at 0, where the inverse is free, and one witness elsewhere.
example : run (p := 2) (.isZero 0) 3 1 (varHeap 2) = (true, 3, 2) := by native_decide
example : run (p := 3) (.isZero 0) 3 1 (varHeap 3) = (true, 5, 3) := by native_decide
example : run (p := 5) (.isZero 0) 3 1 (varHeap 5) = (true, 9, 5) := by native_decide
example : run (p := 7) (.isZero 0) 3 1 (varHeap 7) = (true, 13, 7) := by native_decide
example : run (p := 13) (.isZero 0) 3 1 (varHeap 13) = (true, 25, 13) := by native_decide

-- Num2bits has one witness per value below `2 ^ w` when `2 ^ w ≤ p`, and none when the row is `1`.
example : run (p := 2) (.num2bits 1 0) 2 1 (varHeap 2) = (true, 2, 2) := by native_decide
example : run (p := 2) (.num2bits 2 0) 3 1 (varHeap 2) = (true, 0, 0) := by native_decide
example : run (p := 3) (.num2bits 1 0) 2 1 (varHeap 3) = (true, 2, 2) := by native_decide
example : run (p := 5) (.num2bits 2 0) 3 1 (varHeap 5) = (true, 4, 4) := by native_decide
example : run (p := 5) (.num2bits 3 0) 4 1 (varHeap 5) = (true, 0, 0) := by native_decide
example : run (p := 7) (.num2bits 0 0) 1 1 (varHeap 7) = (true, 1, 1) := by native_decide
example : run (p := 7) (.num2bits 2 0) 3 1 (varHeap 7) = (true, 4, 4) := by native_decide
example : run (p := 7) (.num2bits 3 0) 4 1 (varHeap 7) = (true, 0, 0) := by native_decide
example : run (p := 13) (.num2bits 3 0) 4 1 (varHeap 13) = (true, 8, 8) := by native_decide

/-! ### Other operand shapes -/

-- The constant 0.
example : run (p := 7) (.eq0 0) 0 0 (constHeap 7) = (true, 1, 1) := by native_decide
example : run (p := 7) (.share 0) 1 0 (constHeap 7) = (true, 1, 1) := by native_decide
example : run (p := 7) (.isZero 0) 2 0 (constHeap 7) = (true, 7, 1) := by native_decide
example : run (p := 7) (.num2bits 2 0) 2 0 (constHeap 7) = (true, 1, 1) := by native_decide

-- `v0·v1 + 3`, which is 0 at six of the 49 pairs.
example : run (p := 7) (.eq0 4) 2 2 (compHeap 7) = (true, 6, 6) := by native_decide
example : run (p := 7) (.share 4) 3 2 (compHeap 7) = (true, 49, 49) := by native_decide
example : run (p := 7) (.isZero 4) 4 2 (compHeap 7) = (true, 85, 49) := by native_decide
example : (run (p := 7) (.num2bits 2 4) 4 2 (compHeap 7)).1 = true := by native_decide

-- The operand is the gate's own first slot.
example : (run (p := 7) (.share 0) 1 0 (varHeap 7)).1 = true := by native_decide
example : (run (p := 7) (.isZero 0) 2 0 (varHeap 7)).1 = true := by native_decide
example : (run (p := 7) (.num2bits 2 0) 2 0 (varHeap 7)).1 = true := by native_decide

-- The second of two copies on one heap, with the first one's slots free. isZero and num2bits
-- reuse the first one's constants, and share reuses none of its nodes.
example : runTwice (p := 3) (.share 0) 3 1 (varHeap 3) = (true, 12, 12) := by native_decide
example : runTwice (p := 3) (.isZero 0) 5 1 (varHeap 3) = (true, 80, 48) := by native_decide
example : runTwice (p := 3) (.num2bits 1 0) 3 1 (varHeap 3) = (true, 8, 8) := by native_decide

/-! ### The witness generator and `toCs` use the same slots and rows -/

/-- For every input value, `toWg` writes the input then `gateWitness`. -/
def wgWrites [Fact p.Prime] (g : Gate) : Bool :=
  Opt.foldRange 0 p true fun ok x ↦ ok &&
    match (Circuit.toWg #[g] (varHeap p) 1).run? (by exact #v[(x : ZMod p)]) with
    | .ok trace => trace == #[(x : ZMod p)] ++ gateWitness g fun _ ↦ (x : ZMod p)
    | .error _ => false

example : wgWrites (p := 7) (.eq0 0) = true := by native_decide
example : wgWrites (p := 7) (.share 0) = true := by native_decide
example : wgWrites (p := 13) (.isZero 0) = true := by native_decide
example : wgWrites (p := 13) (.num2bits 3 0) = true := by native_decide

/-- `toCs` emits the builder's rows over the builder's heap. -/
def csEmits (g : Gate) : Bool :=
  let cs := Circuit.toCs #[g] (varHeap p) 1
  let (rows, σ') := build g 1 (varHeap p)
  cs.eq0s == rows && cs.σ.exprs == σ'.exprs

example : csEmits (p := 7) (.eq0 0) = true := by native_decide
example : csEmits (p := 7) (.share 0) = true := by native_decide
example : csEmits (p := 7) (.isZero 0) = true := by native_decide
example : csEmits (p := 7) (.num2bits 2 0) = true := by native_decide

/-! ### Planted bugs, each of which the checks catch -/

/-- num2bits with its last bit row dropped. -/
def num2bitsDropBit (s w : ℕ) (e : ExprRef) : HashConsM p (Array ExprRef) := do
  let bits ← (Array.range w).mapM (λ idx ↦ mkVar (s + idx))
  let bitRows ← bits.mapM (λ bit ↦ do mkMul bit (← mkSub (← mkConstant 1) bit))
  let value ← if 2 ^ w ≤ p then (do mkSub (← mkBits2num bits) e) else mkConstant 1
  return bitRows.pop.push value

/-- isZero with the sign of `o` flipped in its first row. -/
def isZeroFlip (s : ℕ) (e : ExprRef) : HashConsM p (Array ExprRef) := do
  let inv ← mkVar s
  let o ← mkVar (s + 1)
  let r1 ← (← (← mkConstant 1) - (← inv * e)) + o
  let r2 ← o * e
  return #[r1, r2]

/-- The checks of `g` on the rows of `m` instead of `g`'s builder. -/
def runOn [Fact p.Prime] (g : Gate) (n s : ℕ) (σ : HashConsSt p) (m : HashConsM p (Array ExprRef)) :
    Bool :=
  let (rows, σ') := m.run σ
  (checkGate n s σ σ' g rows).1

-- The same harness passes the real builders' rows.
example : runOn (p := 7) (.num2bits 2 0) 3 1 (varHeap 7)
    (do let (_, rows, _) ← ConstraintSystem.num2bits #[] 1 2 0; return rows) = true := by
  native_decide
example : runOn (p := 7) (.isZero 0) 3 1 (varHeap 7)
    (do let (_, rows, _) ← ConstraintSystem.isZero #[] 1 0; return rows) = true := by
  native_decide
example : runOn (p := 7) (.num2bits 2 0) 3 1 (varHeap 7) (num2bitsDropBit 1 2 0) = false := by
  native_decide
example : runOn (p := 7) (.isZero 0) 3 1 (varHeap 7) (isZeroFlip 1 0) = false := by native_decide

/-- Soundness with the outputs expected at `s + off t` and equal to `outs val t`. -/
def soundWith [Fact p.Prime] (g : Gate) (n s : ℕ) (σ : HashConsSt p) (off : ℕ → ℕ)
    (outs : (ExprRef → ZMod p) → ℕ → ZMod p) : Bool :=
  let (rows, σ') := build g s σ
  (exhaust n σ' rows (fun Γ ↦ !operandsEvalB Γ σ g (valOf Γ σ) || !rowsHoldFastB Γ σ' rows ||
    Opt.foldRange 0 g.numAllocStep true fun ok t ↦
      ok && (Γ[s + off t]? == some (outs (valOf Γ σ) t)))
    (fun _ ↦ false)).1

/-- Completeness with `wit val` as the honest witness. -/
def completeWith [Fact p.Prime] (g : Gate) (n s : ℕ) (σ : HashConsSt p)
    (wit : (ExprRef → ZMod p) → Array (ZMod p)) : Bool :=
  let (rows, σ') := build g s σ
  (exhaust n σ' rows (fun Γ ↦ !operandsEvalB Γ σ g (valOf Γ σ) ||
    !decide (stepConstraint g (valOf Γ σ)) || !slotsHoldB Γ s (wit (valOf Γ σ)) ||
    rowsHoldFastB Γ σ' rows) (fun _ ↦ false)).1

-- The right offset and outputs pass, so the mutations below are what fails.
example : soundWith (p := 7) (.isZero 0) 3 1 (varHeap 7) (fun t ↦ 1 + t)
    (fun val _ ↦ if val 0 = 0 then 1 else 0) = true := by native_decide
example : soundWith (p := 7) (.isZero 0) 3 1 (varHeap 7) (fun t ↦ t)
    (fun val _ ↦ if val 0 = 0 then 1 else 0) = false := by native_decide
example : soundWith (p := 7) (.num2bits 2 0) 3 1 (varHeap 7) (fun t ↦ t)
    (fun val t ↦ (num2bitsLsbPureV 2 (val 0))[t]!) = true := by native_decide
example : soundWith (p := 7) (.num2bits 2 0) 3 1 (varHeap 7) (fun t ↦ t)
    (fun val t ↦ (num2bitsLsbPureV 2 (val 0))[1 - t]!) = false := by native_decide
example : completeWith (p := 7) (.isZero 0) 3 1 (varHeap 7)
    (fun val ↦ #[(val 0)⁻¹, if val 0 = 0 then 1 else 0]) = true := by native_decide
example : completeWith (p := 7) (.isZero 0) 3 1 (varHeap 7)
    (fun val ↦ #[if val 0 = 0 then 1 else 0, (val 0)⁻¹]) = false := by native_decide

end Clap.Test.SoundComplete.Gates
