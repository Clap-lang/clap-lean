import Clap.Asm.rows
import Clap.Lang.Data.FArray.asm
import Clap.Lang.Data.Widths
import Clap.Asm.SHA256.spec
import Clap.Model.WitnessGenerator.toWg
import Clap.Lang.Data.FArray.normalized

namespace Clap

section

variable {p : ℕ}

def maj3Witness (a b c : ZMod p) : ZMod p := a * b + c * (a + b - 2 * (a * b))

def maj3Constraint {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 3] [OfNat α 4] [OfNat α 6] [OfNat α 9]
  [OfNat α 12] (o a b c : α) : α :=
  (o + a + b - 9 * c + 3) * (a + b + 6 * c - 4) + 12

@[simp, grind =]
lemma maj3Constraint_maj3Witness {a b c : ZMod p} (ha : isBit a) (hb : isBit b) (hc : isBit c) :
  maj3Constraint (maj3Witness a b c) a b c = 0 := by grind [=maj3Constraint, maj3Witness]

variable [Fact p.Prime] [Fact (3 < p)]

@[grind .]
lemma eq_maj3Witness_of_maj3Constraint {o a b c : ZMod p}
  (ha : isBit a) (hb : isBit b) (hc : isBit c)
  (h : maj3Constraint o a b c = 0) : o = maj3Witness a b c := by
  have h3_lt : 3 < p := Fact.out
  have h4_lt : 4 < p := by
    rcases (by omega : p = 4 ∨ 4 < p) with rfl | h
    · exact absurd (Fact.out : Nat.Prime 4) (by decide)
    · exact h
  have h3 : (3 : ZMod p) ≠ 0 := ofNat_ne_zero_of_lt h3_lt
  have h4 : (4 : ZMod p) ≠ 0 := ofNat_ne_zero_of_lt h4_lt
  have h_diff :
    maj3Constraint o a b c - maj3Constraint (maj3Witness a b c) a b c = (a + b + 6 * c - 4) * (o - maj3Witness a b c) := by
    grind [=maj3Constraint]
  grind

end

open OhMyGodAnotherExpr

@[simp, grind _=_]
lemma eval_maj3Constraint {p n k : ℕ} {inputs : Vector (ZMod p) n} {locals : Vector (ZMod p) k}
  {o a b c : OhMyGodAnotherExpr p n k} :
  (maj3Constraint o a b c).eval inputs locals =
  maj3Constraint
    (o.eval inputs locals)
    (a.eval inputs locals)
    (b.eval inputs locals)
    (c.eval inputs locals) := by
  simp [maj3Constraint, OhMyGodAnotherExpr.eval, BinaryOp.apply, add_eq_binary_op, sub_eq_binary_op,
    mul_eq_binary_op, ofNat_eq_const]

abbrev maj32Spec (p : ℕ) [Fact p.Prime] [Fact (3 < p)] : LawfulGateSpec p where
  numInputs      := 96
  numPrivate     := 0
  numPublic      := 32
  numConstraints := 96 + 32
  inputProp ins  := ∀ i : Fin 96, isBit ins[i]

  constraints :=
    Vector.ofFn (fun i : Fin 96 ↦ OhMyGodAnotherExpr.isBit (input i)) ++
    Vector.ofFn fun i : Fin 32 ↦
      letI a   : OhMyGodAnotherExpr p 96 32 := input ⟨i, by grind⟩
      letI b   : OhMyGodAnotherExpr p 96 32 := input ⟨32 + i, by grind⟩
      letI c   : OhMyGodAnotherExpr p 96 32 := input ⟨64 + i, by grind⟩
      letI out : OhMyGodAnotherExpr p 96 32 := local ⟨i, by grind⟩
      maj3Constraint out a b c

  witness xs :=
    (
      #v[],
      Vector.ofFn fun i : Fin 32 ↦ maj3Witness xs[i.val] xs[32 + i.val] xs[64 + i.val]
    )

  sound := by
    intro inputs locals out h
    rw [constraintsHold_append, constraintsHold_ofFn, constraintsHold_ofFn] at h
    obtain ⟨h_bits, h_rows⟩ := h
    have h_bit : ∀ i : Fin 96, isBit inputs[i] := fun i ↦ by
      simpa [OhMyGodAnotherExpr.eval] using eval_isBit_eq_zero_iff.mp (h_bits i)
    refine ⟨h_bit, ?_⟩
    ext i hi
    have := h_rows ⟨i, hi⟩
    rw [eval_maj3Constraint] at this
    simp only [OhMyGodAnotherExpr.eval, Fin.getElem_fin] at this
    rw [Vector.getElem_append] at this
    simp only [show ¬ i < 0 by omega, dite_false, Nat.sub_zero] at this
    simp only [Vector.getElem_ofFn]
    exact eq_maj3Witness_of_maj3Constraint (h_bit ⟨i, by omega⟩) (h_bit ⟨32 + i, by omega⟩)
      (h_bit ⟨64 + i, by omega⟩) this

  complete := by
    intro inputs h_bits
    rw [constraintsHold_append, constraintsHold_ofFn, constraintsHold_ofFn]
    refine ⟨fun i ↦ eval_isBit_eq_zero_iff.mpr (by simpa [OhMyGodAnotherExpr.eval] using h_bits i),
      fun i ↦ ?_⟩
    rw [eval_maj3Constraint]
    simp only [OhMyGodAnotherExpr.eval, Fin.getElem_fin]
    rw [Vector.getElem_append]
    simpa using maj3Constraint_maj3Witness (h_bits ⟨i, by omega⟩) (h_bits ⟨32 + i, by omega⟩)
      (h_bits ⟨64 + i, by omega⟩)

def maj32Bits (bs : Vector Bool 96) : Vector Bool 32 :=
  Vector.ofFn fun i ↦
    letI a := bs[i.val]
    letI b := bs[32 + i.val]
    letI c := bs[64 + i.val]
    (a && b) ^^ (a && c) ^^ (b && c)

namespace maj32Spec

open Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)] {bs : Vector Bool 96}

@[simp, grind .]
lemma inputProp_bitsToZMod :
  (maj32Spec p).inputProp (bitsToZMod bs) := by
  intro i
  simp only [bitsToZMod, Fin.getElem_fin, Vector.getElem_map]
  split <;> simp

@[simp, grind _=_]
lemma outputs_bitsToZMod :
  (maj32Spec p).outputs (bitsToZMod bs) = bitsToZMod (maj32Bits bs) := by
  ext i hi
  change i < 32 at hi
  simp only [GateSpec.outputs, maj32Spec, bitsToZMod, maj32Bits, maj3Witness, Vector.getElem_map,
    Vector.getElem_ofFn]
  cases bs[i] <;> cases bs[32 + i] <;> cases bs[64 + i] <;> norm_num

end maj32Spec

namespace Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

def maj32 (a b c : F32 p) : ClapM p (F32 p) := FArray.asm (maj32Spec p) (a ++ b ++ c)

namespace maj32

lemma convertsM
  {state : ClapMState p}
  {a b c : F32 p}
  {a_val b_val c_val : BitVec 32}
  (h₁ : FArray.NormalizedWithValues state a a_val)
  (h₂ : FArray.NormalizedWithValues state b b_val)
  (h₃ : FArray.NormalizedWithValues state c c_val) :
  ConvertsM FArray.conversion (maj32 a b c) state (Spec.SHA256.Maj a_val b_val c_val).toBits True := by
  have h_eq : maj32Bits (a_val.toBits ++ b_val.toBits ++ c_val.toBits) =
      (Spec.SHA256.Maj a_val b_val c_val).toBits := by
    ext i hi
    obtain ⟨ha, hb, hc⟩ := getElem_append₃ (a := a_val.toBits) (b := b_val.toBits)
      (c := c_val.toBits) hi
    simp only [Nat.reduceAdd] at hc
    simp only [maj32Bits, Vector.getElem_ofFn]
    rw [ha, hb, hc]
    simp [Spec.SHA256.Maj]
  rw [← h_eq]
  exact FArray.asm.convertsM (spec := maj32Spec p) maj32Bits
    maj32Spec.outputs_bitsToZMod maj32Spec.inputProp_bitsToZMod
    (FArray.converts_append (FArray.converts_append h₁ h₂) h₃)

end maj32

end Lang

end Clap
