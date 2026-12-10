import Clap.Model.Asm

namespace Clap

open OhMyGodAnotherExpr

variable {p n k : ℕ}

section ConstraintsHold

variable {m₁ m₂ m : ℕ} {inputs : Vector (ZMod p) n} {locals : Vector (ZMod p) k}

@[simp, grind _=_]
lemma constraintsHold_append {A : Vector (OhMyGodAnotherExpr p n k) m₁}
                             {B : Vector (OhMyGodAnotherExpr p n k) m₂} :
  constraintsHold (A ++ B) inputs locals ↔
  constraintsHold A inputs locals ∧ constraintsHold B inputs locals := by
  simp [constraintsHold, or_imp, forall_and]

@[simp, grind =]
lemma constraintsHold_ofFn {f : Fin m → OhMyGodAnotherExpr p n k} :
  constraintsHold (Vector.ofFn f) inputs locals ↔ ∀ i, (f i).eval inputs locals = 0 := by
  simp [constraintsHold]

end ConstraintsHold

lemma getElem_append₃ {α : Type} {w i : ℕ} {a b c : Vector α w} (hi : i < w) :
  (a ++ b ++ c)[i]'(by grind) = a[i] ∧
  (a ++ b ++ c)[w + i]'(by grind) = b[i] ∧
  (a ++ b ++ c)[w + w + i]'(by grind) = c[i] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Vector.getElem_append, hi]
  grind

@[grind .]
lemma ofNat_ne_zero_of_lt {n : ℕ} [n.AtLeastTwo] (hn : n < p) : (OfNat.ofNat n : ZMod p) ≠ 0 := by
  have h_pos : 0 < n := by have := Nat.AtLeastTwo.one_lt (n := n); omega
  exact_mod_cast (NeZero.of_not_dvd (R := ZMod p) (Nat.not_dvd_of_pos_of_lt h_pos hn)).out

@[simp]
abbrev isBit (x : ZMod p) : Prop := x = 0 ∨ x = 1

namespace OhMyGodAnotherExpr

def isBit (e : OhMyGodAnotherExpr p n k) : OhMyGodAnotherExpr p n k := e * (1 - e)

variable {inputs : Vector (ZMod p) n} {locals : Vector (ZMod p) k} {e : OhMyGodAnotherExpr p n k}

@[simp, grind _=_]
lemma eval_isBit : (isBit e).eval inputs locals = e.eval inputs locals * (1 - e.eval inputs locals) := by
  simp [isBit, eval, BinaryOp.apply, mul_eq_binary_op, sub_eq_binary_op, ofNat_eq_const]

@[grind _=_]
lemma eval_isBit_eq_zero_iff [Fact p.Prime] :
  (isBit e).eval inputs locals = 0 ↔ Clap.isBit (e.eval inputs locals) := by
  rw [eval_isBit, mul_eq_zero, sub_eq_zero, @eq_comm _ 1, Clap.isBit]

end OhMyGodAnotherExpr

end Clap
