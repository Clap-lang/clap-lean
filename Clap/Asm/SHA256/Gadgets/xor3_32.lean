import Clap.Asm.rows
import Clap.Lang.Data.FArray.asm
import Clap.Lang.Data.Widths
import Clap.Lang.Data.FArray.normalized

namespace Clap

section

variable {p : ℕ}

def xor3Witness (a b c : ZMod p) : ZMod p :=
  a + b - 2 * a * b + c - 2 * (a + b - 2 * a * b) * c

def xor3Constraint {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 1] [OfNat α 2] [OfNat α 4]
  [OfNat α 6] [OfNat α 7] [OfNat α 24] (o a b c : α) : α :=
  (o + 2 * a + 2 * b + 7 * c) * (a + b - 4 * c + 1) - (6 * a + 6 * b - 24 * c)

@[simp, grind =]
lemma xor3Constraint_xor3Witness {a b c : ZMod p} (ha : isBit a) (hb : isBit b) (hc : isBit c) :
  xor3Constraint (xor3Witness a b c) a b c = 0 := by grind [=xor3Constraint, xor3Witness]

variable [Fact p.Prime] [Fact (3 < p)]

@[grind .]
lemma eq_xor3Witness_of_xor3Constraint {o a b c : ZMod p}
  (ha : isBit a) (hb : isBit b) (hc : isBit c)
  (h : xor3Constraint o a b c = 0) : o = xor3Witness a b c := by
  have h3_lt : 3 < p := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := ofNat_ne_zero_of_lt (n := 2) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := ofNat_ne_zero_of_lt h3_lt
  have h_diff :
    xor3Constraint o a b c - xor3Constraint (xor3Witness a b c) a b c =
      (a + b - 4 * c + 1) * (o - xor3Witness a b c) := by
    grind [=xor3Constraint]
  grind

end

open OhMyGodAnotherExpr

@[simp, grind _=_]
lemma eval_xor3Constraint {p n k : ℕ} {inputs : Vector (ZMod p) n} {locals : Vector (ZMod p) k}
  {o a b c : OhMyGodAnotherExpr p n k} :
  (xor3Constraint o a b c).eval inputs locals =
  xor3Constraint
    (o.eval inputs locals)
    (a.eval inputs locals)
    (b.eval inputs locals)
    (c.eval inputs locals) := by
  simp [xor3Constraint, OhMyGodAnotherExpr.eval, BinaryOp.apply, add_eq_binary_op, sub_eq_binary_op,
    mul_eq_binary_op, ofNat_eq_const]

abbrev xor3_32Spec (p : ℕ) [Fact p.Prime] [Fact (3 < p)] : LawfulGateSpec p where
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
      xor3Constraint out a b c

  witness xs :=
    (
      #v[],
      Vector.ofFn fun i : Fin 32 ↦ xor3Witness xs[i.val] xs[32 + i.val] xs[64 + i.val]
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
    rw [eval_xor3Constraint] at this
    simp only [OhMyGodAnotherExpr.eval, Fin.getElem_fin] at this
    rw [Vector.getElem_append] at this
    simp only [show ¬ i < 0 by omega, dite_false, Nat.sub_zero] at this
    simp only [Vector.getElem_ofFn]
    exact eq_xor3Witness_of_xor3Constraint (h_bit ⟨i, by omega⟩) (h_bit ⟨32 + i, by omega⟩)
      (h_bit ⟨64 + i, by omega⟩) this

  complete := by
    intro inputs h_bits
    rw [constraintsHold_append, constraintsHold_ofFn, constraintsHold_ofFn]
    refine ⟨fun i ↦ eval_isBit_eq_zero_iff.mpr (by simpa [OhMyGodAnotherExpr.eval] using h_bits i),
      fun i ↦ ?_⟩
    rw [eval_xor3Constraint]
    simp only [OhMyGodAnotherExpr.eval, Fin.getElem_fin]
    rw [Vector.getElem_append]
    simpa using xor3Constraint_xor3Witness (h_bits ⟨i, by omega⟩) (h_bits ⟨32 + i, by omega⟩)
      (h_bits ⟨64 + i, by omega⟩)

def xor3_32Bits (bs : Vector Bool 96) : Vector Bool 32 :=
  Vector.ofFn fun i ↦
    letI a := bs[i.val]
    letI b := bs[32 + i.val]
    letI c := bs[64 + i.val]
    a ^^ b ^^ c

namespace xor3_32Spec

open Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)] {bs : Vector Bool 96}

@[simp, grind .]
lemma inputProp_bitsToZMod :
  (xor3_32Spec p).inputProp (bitsToZMod bs) := by
  intro i
  simp only [bitsToZMod, Fin.getElem_fin, Vector.getElem_map]
  split <;> simp

@[simp, grind _=_]
lemma outputs_bitsToZMod :
  (xor3_32Spec p).outputs (bitsToZMod bs) = bitsToZMod (xor3_32Bits bs) := by
  ext i hi
  change i < 32 at hi
  simp only [GateSpec.outputs, xor3_32Spec, bitsToZMod, xor3_32Bits, xor3Witness,
    Vector.getElem_map, Vector.getElem_ofFn]
  cases bs[i] <;> cases bs[32 + i] <;> cases bs[64 + i] <;> norm_num

end xor3_32Spec

namespace Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

def xor3_32 (a b c : F32 p) : ClapM p (F32 p) := FArray.asm (xor3_32Spec p) (a ++ b ++ c)

namespace xor3_32

lemma convertsM
  {state : ClapMState p}
  {a b c : F32 p}
  {a_val b_val c_val : BitVec 32}
  (h₁ : FArray.NormalizedWithValues state a a_val)
  (h₂ : FArray.NormalizedWithValues state b b_val)
  (h₃ : FArray.NormalizedWithValues state c c_val) :
  ConvertsM FArray.conversion (xor3_32 a b c) state (a_val ^^^ b_val ^^^ c_val).toBits True := by
  have h_eq : xor3_32Bits (a_val.toBits ++ b_val.toBits ++ c_val.toBits) = (a_val ^^^ b_val ^^^ c_val).toBits := by
    ext i hi
    obtain ⟨ha, hb, hc⟩ := getElem_append₃ (a := a_val.toBits) (b := b_val.toBits)
      (c := c_val.toBits) hi
    simp only [Nat.reduceAdd] at hc
    simp only [xor3_32Bits, Vector.getElem_ofFn]
    rw [ha, hb, hc]
    simp
  rw [← h_eq]
  exact FArray.asm.convertsM (spec := xor3_32Spec p) xor3_32Bits
    xor3_32Spec.outputs_bitsToZMod xor3_32Spec.inputProp_bitsToZMod
    (FArray.converts_append (FArray.converts_append h₁ h₂) h₃)

end xor3_32

end Lang

end Clap
