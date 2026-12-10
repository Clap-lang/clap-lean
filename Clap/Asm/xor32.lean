import Clap.Asm.Rows
import Clap.Lang.Data.FArray.asm
import Clap.Lang.Data.Widths

namespace Clap

open OhMyGodAnotherExpr

abbrev xor32Spec (p : ℕ) [Fact p.Prime] : LawfulGateSpec p where
  numInputs      := 64
  numPrivate     := 0
  numPublic      := 32
  numConstraints := 64 + 32
  inputProp ins  := ∀ i : Fin 64, isBit ins[i]

  constraints :=
    Vector.ofFn (fun i : Fin 64 ↦ OhMyGodAnotherExpr.isBit (input i)) ++
    Vector.ofFn fun i : Fin 32 ↦
      letI a   : OhMyGodAnotherExpr p 64 32 := input ⟨i, by grind⟩
      letI b   : OhMyGodAnotherExpr p 64 32 := input ⟨32 + i, by grind⟩
      letI out : OhMyGodAnotherExpr p 64 32 := local ⟨i, by grind⟩
      out - (a + b - 2 * a * b)

  witness xs :=
    (
      #v[],
      Vector.ofFn fun i : Fin 32 ↦
        xs[i.val] + xs[32 + i.val] - 2 * xs[i.val] * xs[32 + i.val]
    )

  sound := by
    intro inputs locals out h
    rw [constraintsHold_append, constraintsHold_ofFn, constraintsHold_ofFn] at h
    obtain ⟨h_bits, h_xor⟩ := h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := eval_isBit_eq_zero_iff.mp (h_bits i)
      simpa [OhMyGodAnotherExpr.eval] using this
    · ext i hi
      have := h_xor ⟨i, hi⟩
      simp [OhMyGodAnotherExpr.eval, BinaryOp.apply, sub_eq_binary_op, add_eq_binary_op,
        mul_eq_binary_op, ofNat_eq_const, sub_eq_zero] at this
      rw [Vector.getElem_append] at this
      simpa using this

  complete := by
    intro inputs h_bits
    rw [constraintsHold_append, constraintsHold_ofFn, constraintsHold_ofFn]
    refine ⟨fun i ↦ eval_isBit_eq_zero_iff.mpr (by simpa [OhMyGodAnotherExpr.eval] using h_bits i), fun i ↦ ?_⟩
    simp [OhMyGodAnotherExpr.eval, BinaryOp.apply, sub_eq_binary_op, add_eq_binary_op,
      mul_eq_binary_op, ofNat_eq_const]
    rw [Vector.getElem_append]
    simp

def xor32Bits (bs : Vector Bool 64) : Vector Bool 32 :=
  Vector.ofFn fun i ↦ bs[i.val] ^^ bs[32 + i.val]

namespace xor32Spec

open Lang

variable {p : ℕ} [Fact p.Prime] {bs : Vector Bool 64}

lemma inputProp_bitsToZMod :
  (xor32Spec p).inputProp (bitsToZMod bs) := by
  intro i
  simp only [bitsToZMod, Fin.getElem_fin, Vector.getElem_map]
  split <;> simp

lemma outputs_bitsToZMod :
  (xor32Spec p).outputs (bitsToZMod bs) = bitsToZMod (xor32Bits bs) := by
  ext i hi
  change i < 32 at hi
  simp only [GateSpec.outputs, xor32Spec, bitsToZMod, xor32Bits, Vector.getElem_map,
    Vector.getElem_ofFn]
  cases bs[i] <;> cases bs[32 + i] <;> norm_num

end xor32Spec

namespace Lang

variable {p : ℕ} [Fact p.Prime]

def xor32 (a b : F32 p) : ClapM p (F32 p) := FArray.asm (xor32Spec p) (a ++ b)

namespace xor32

lemma convertsM
  {state : ClapMState p}
  {a b : F32 p}
  {a_val b_val : Vector Bool 32}
  (h_a : Converts FArray.conversion state a a_val)
  (h_b : Converts FArray.conversion state b b_val) :
  ConvertsM FArray.conversion
    (xor32 a b)
    state
    (Vector.ofFn fun i ↦ a_val[i] ^^ b_val[i])
    True := by
  have h_eq : (Vector.ofFn fun i : Fin 32 ↦ a_val[i] ^^ b_val[i]) = xor32Bits (a_val ++ b_val) := by
    ext i hi
    simp only [xor32Bits, Vector.getElem_ofFn]
    rw [Vector.getElem_append, Vector.getElem_append]
    simp [hi]
  rw [h_eq]
  exact FArray.asm.convertsM (spec := xor32Spec p) xor32Bits
    xor32Spec.outputs_bitsToZMod xor32Spec.inputProp_bitsToZMod
    (FArray.converts_append h_a h_b)

end xor32

end Lang

end Clap
