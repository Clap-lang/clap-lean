import Clap.SoundComplete.Gates.Basic
import Clap.Compiler.Opt.Pass

/-! Bool mirrors of the gate statements, proved equal to them, and an exhaustive test harness. -/

namespace Clap.Test.SoundComplete

open Clap.SoundComplete HashConsM ConstraintSystem
open EvalSt (FpmulHolds stepConstraint stepOutputs)

variable {p : ℕ}

/-! ### Loops -/

theorem foldRange_go_and (hi : ℕ) (f : ℕ → Bool) :
    ∀ n i acc, hi - i = n → (Opt.foldRange.go (hi := hi) (f := fun ok i ↦ ok && f i) i acc = true ↔
      acc = true ∧ ∀ j, i ≤ j → j < hi → f j = true)
  | 0, i, acc, h => by
    rw [Opt.foldRange.go, if_neg (by omega)]
    exact ⟨fun h' ↦ ⟨h', fun j hj hj' ↦ absurd hj' (by omega)⟩, fun h' ↦ h'.1⟩
  | n + 1, i, acc, h => by
    rw [Opt.foldRange.go, if_pos (by omega), foldRange_go_and hi f n (i + 1) _ (by omega)]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨ha, hf⟩, hrest⟩
      refine ⟨ha, fun j hj hj' ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact hf
      · exact hrest j hj hj'
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, hall i le_rfl (by omega)⟩, fun j hj hj' ↦ hall j (by omega) hj'⟩

/-- An and-loop is true exactly when its test holds at every index. -/
theorem foldRange_and_iff (lo hi : ℕ) (f : ℕ → Bool) :
    Opt.foldRange lo hi true (fun ok i ↦ ok && f i) = true ↔ ∀ i, lo ≤ i → i < hi → f i = true := by
  unfold Opt.foldRange
  rw [foldRange_go_and hi f _ lo true rfl]
  simp

/-! ### Mirrors -/

/-- `RowsHold`, evaluating each row on its own. -/
def rowsHoldB (Γ : VarStore p) (σ : HashConsSt p) (rows : Array ExprRef) : Bool :=
  Opt.foldRange 0 rows.size true fun ok i ↦ ok && ([Γ, σ|rows[i]!] == some 0)

theorem rowsHoldB_iff {Γ : VarStore p} {σ : HashConsSt p} {rows : Array ExprRef} :
    rowsHoldB Γ σ rows = true ↔ RowsHold Γ σ rows := by
  rw [rowsHoldB, foldRange_and_iff]
  simp only [beq_iff_eq, Nat.zero_le, true_implies]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
    have := h i hi
    rwa [getElem!_pos rows i hi] at this
  · intro h i hi
    rw [getElem!_pos rows i hi]
    exact h _ (Array.getElem_mem hi)

/-- `RowsHold`, reading every row from one cache over the whole heap. -/
def rowsHoldFastB (Γ : VarStore p) (σ : HashConsSt p) (rows : Array ExprRef) : Bool :=
  let cache := Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄
  Opt.foldRange 0 rows.size true fun ok i ↦ ok && (cache[rows[i]!]? == some (some 0))

theorem rowsHoldFastB_eq {Γ : VarStore p} {σ : HashConsSt p} (hσ : 0 < σ.size)
    (rows : Array ExprRef) : rowsHoldFastB Γ σ rows = rowsHoldB Γ σ rows := by
  have key : ∀ c, ((Expr.evalWithCache Γ #[] ⦃σ.size - 1, σ⦄)[c]? == some (some 0)) =
      ([Γ, σ|c] == some 0) := fun c ↦ by
    rw [getElem?_evalWithCache_last hσ]
    split
    · simp
    · rename_i hc
      rw [eval_eq_none_of_le (not_lt.mp hc)]
      rfl
  simp only [rowsHoldFastB, rowsHoldB, key]

theorem rowsHoldFastB_iff {Γ : VarStore p} {σ : HashConsSt p} (hσ : 0 < σ.size)
    {rows : Array ExprRef} : rowsHoldFastB Γ σ rows = true ↔ RowsHold Γ σ rows := by
  rw [rowsHoldFastB_eq hσ, rowsHoldB_iff]

/-- `SlotsHold`. -/
def slotsHoldB (Γ : VarStore p) (s : ℕ) (vs : Array (ZMod p)) : Bool :=
  Opt.foldRange 0 vs.size true fun ok j ↦ ok && (Γ[s + j]? == some vs[j]!)

theorem slotsHoldB_iff {Γ : VarStore p} {s : ℕ} {vs : Array (ZMod p)} :
    slotsHoldB Γ s vs = true ↔ SlotsHold Γ s vs := by
  rw [slotsHoldB, foldRange_and_iff]
  simp only [beq_iff_eq, Nat.zero_le, true_implies, SlotsHold]
  constructor
  · intro h j hj
    have := h j hj
    rwa [getElem!_pos vs j hj] at this
  · intro h j hj
    rw [getElem!_pos vs j hj]
    exact h j hj

/-- `OperandsEval`. -/
def operandsEvalB (Γ : VarStore p) (σ : HashConsSt p) (g : Gate) (val : ExprRef → ZMod p) : Bool :=
  let args := (Gate.args g).toArray
  Opt.foldRange 0 args.size true fun ok i ↦
    ok && (decide (args[i]! < σ.size) && ([Γ, σ|args[i]!] == some (val args[i]!)))

theorem operandsEvalB_iff {Γ : VarStore p} {σ : HashConsSt p} {g : Gate} {val : ExprRef → ZMod p} :
    operandsEvalB Γ σ g val = true ↔ OperandsEval Γ σ g val := by
  rw [operandsEvalB, foldRange_and_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.zero_le, true_implies,
    OperandsEval, HasVal]
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (List.mem_toArray.mpr he)
    have := h i hi
    rwa [getElem!_pos _ i hi] at this
  · intro h i hi
    rw [getElem!_pos _ i hi]
    exact h _ (List.mem_toArray.mp (Array.getElem_mem hi))

local instance instDecidableStepConstraint (g : Gate) (val : ExprRef → ZMod p) :
    Decidable (stepConstraint g val) := by
  cases g <;> simp only [stepConstraint, FpmulHolds] <;> infer_instance

/-- `StepHolds`. -/
def stepHoldsB (Γ : VarStore p) (s : ℕ) (g : Gate) (val : ExprRef → ZMod p) : Bool :=
  decide (stepConstraint g val) && Opt.foldRange 0 g.numAllocStep true fun ok t ↦
    ok && (Γ[s + outputOffset g + t]? == some (stepOutputs g val)[t]!)

theorem stepHoldsB_iff {Γ : VarStore p} {s : ℕ} {g : Gate} {val : ExprRef → ZMod p} :
    stepHoldsB Γ s g val = true ↔ StepHolds Γ s g val := by
  rw [stepHoldsB, Bool.and_eq_true, foldRange_and_iff, decide_eq_true_iff]
  simp only [beq_iff_eq, Nat.zero_le, true_implies, StepHolds]
  refine and_congr Iff.rfl ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have := h t ht
    rwa [getElem!_pos (stepOutputs g val) t ht] at this
  · rw [getElem!_pos (stepOutputs g val) t ht]
    exact h t ht

/-- `GateSound`. -/
def gateSoundB (Γ : VarStore p) (σ σ' : HashConsSt p) (s : ℕ) (g : Gate) (val : ExprRef → ZMod p)
    (rows : Array ExprRef) : Bool :=
  !operandsEvalB Γ σ g val || !rowsHoldFastB Γ σ' rows || stepHoldsB Γ s g val

theorem gateSoundB_iff {Γ : VarStore p} {σ σ' : HashConsSt p} {s : ℕ} {g : Gate}
    {val : ExprRef → ZMod p} {rows : Array ExprRef} (hσ' : 0 < σ'.size) :
    gateSoundB Γ σ σ' s g val rows = true ↔ GateSound Γ σ σ' s g val rows := by
  rw [GateSound, ← operandsEvalB_iff, ← rowsHoldFastB_iff hσ', ← stepHoldsB_iff, gateSoundB]
  cases operandsEvalB Γ σ g val <;> cases rowsHoldFastB Γ σ' rows <;> simp

/-- `GateComplete`. -/
def gateCompleteB [Fact p.Prime] (Γ : VarStore p) (σ σ' : HashConsSt p) (s : ℕ) (g : Gate)
    (val : ExprRef → ZMod p) (rows : Array ExprRef) : Bool :=
  !operandsEvalB Γ σ g val || !decide (stepConstraint g val) ||
    !slotsHoldB Γ s (gateWitness g val) || rowsHoldFastB Γ σ' rows

theorem gateCompleteB_iff [Fact p.Prime] {Γ : VarStore p} {σ σ' : HashConsSt p} {s : ℕ} {g : Gate}
    {val : ExprRef → ZMod p} {rows : Array ExprRef} (hσ' : 0 < σ'.size) :
    gateCompleteB Γ σ σ' s g val rows = true ↔ GateComplete Γ σ σ' s g val rows := by
  rw [GateComplete, ← operandsEvalB_iff, ← decide_eq_true_iff (p := stepConstraint g val),
    ← slotsHoldB_iff, ← rowsHoldFastB_iff hσ', gateCompleteB]
  cases operandsEvalB Γ σ g val <;> cases decide (stepConstraint g val) <;>
    cases slotsHoldB Γ s (gateWitness g val) <;> simp

/-! ### Harness -/

/-- The store that holds `vs[i]` at slot `i`, leaving out the `none` slots. -/
def storeOf (vs : Array (Option (ZMod p))) : VarStore p :=
  Opt.foldRange 0 vs.size ∅ fun Γ i ↦ match vs[i]! with
    | some v => Γ.insert i v
    | none => Γ

/-- Assignment number `m` of `n` slots, each `none` or a value of `ZMod p`. -/
def decodeSlots (p n m : ℕ) : Array (Option (ZMod p)) :=
  Opt.foldRange 0 n #[] fun acc i ↦
    let d := m / (p + 1) ^ i % (p + 1)
    acc.push (if d = 0 then none else some ((d - 1 : ℕ) : ZMod p))

/-- The operand values under `Γ`. -/
def valOf (Γ : VarStore p) (σ : HashConsSt p) (e : ExprRef) : ZMod p := ([Γ, σ|e]).getD 0

/-- Every assignment of `n` slots passes `check`, and how many of them make the rows hold and how
many meet completeness's hypotheses. -/
def exhaust (n : ℕ) (σ' : HashConsSt p) (rows : Array ExprRef) (check : VarStore p → Bool)
    (premise : VarStore p → Bool) : Bool × ℕ × ℕ :=
  Opt.foldRange 0 ((p + 1) ^ n) (true, 0, 0) fun acc m ↦
    let Γ := storeOf (decodeSlots p n m)
    (acc.1 && check Γ, acc.2.1 + (if rowsHoldFastB Γ σ' rows then 1 else 0),
      acc.2.2 + (if premise Γ then 1 else 0))

/-- The exhaustive check of a gate's two statements, as `exhaust` reports it. -/
def checkGate [Fact p.Prime] (n s : ℕ) (σ σ' : HashConsSt p) (g : Gate) (rows : Array ExprRef) :
    Bool × ℕ × ℕ :=
  exhaust n σ' rows
    (fun Γ ↦ gateSoundB Γ σ σ' s g (valOf Γ σ) rows && gateCompleteB Γ σ σ' s g (valOf Γ σ) rows)
    (fun Γ ↦ operandsEvalB Γ σ g (valOf Γ σ) && decide (stepConstraint g (valOf Γ σ)) &&
      slotsHoldB Γ s (gateWitness g (valOf Γ σ)))

end Clap.Test.SoundComplete
