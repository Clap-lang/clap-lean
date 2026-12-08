import Clap.SoundComplete.Gates.Basic
import Clap.SoundComplete.FpMul.Arith

/-! The honest fpmul block computes `a·b mod p'`. -/

namespace Clap.SoundComplete

open EvalSt (limbsVal FpmulHolds stepConstraint)

variable {p w k : ℕ} {av bv pv : Vector (ZMod p) k}

/-- fpmul's step gives `0 < k`, `2 ^ w ≤ p` and room in the field for the carries' range checks. -/
theorem fpmulHolds_bounds (h : FpmulHolds w k av bv pv) :
    0 < k ∧ 2 ^ w ≤ p ∧ 2 ^ (w + Nat.clog 2 (2 * k - 1) + 2) ≤ p := by
  obtain ⟨-, -, -, hP, -, hF⟩ := h
  refine ⟨Nat.pos_of_ne_zero fun hk ↦ ?_, (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hF,
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hF⟩
  subst hk
  simp [limbsVal] at hP

/-- The quotient limbs are below `2 ^ w` and stand for `A·B / P`. -/
theorem quotient_spec (h : FpmulHolds w k av bv pv) :
    (∀ x ∈ natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv), x.val < 2 ^ w) ∧
      limbsVal w (natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv)) =
        limbsVal w av * limbsVal w bv / limbsVal w pv := by
  obtain ⟨-, hw, -⟩ := fpmulHolds_bounds h
  have hq : limbsVal w av * limbsVal w bv / limbsVal w pv < (2 ^ w) ^ k :=
    (Nat.div_lt_iff_lt_mul h.2.2.2.1).mpr (h.2.2.2.2.1.trans_eq (mul_comm _ _))
  obtain ⟨h1, h2⟩ := natToLimbsV_spec hw hq
  refine ⟨fun x hx ↦ ?_, h2⟩
  obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp hx
  exact h1 ⟨i, hi⟩

/-- The output limbs are below `2 ^ w` and stand for `A·B mod P`. -/
theorem fpMulPureV_spec (h : FpmulHolds w k av bv pv) :
    (∀ x ∈ EvalSt.fpMulPureV w k av bv pv, x.val < 2 ^ w) ∧
      limbsVal w (EvalSt.fpMulPureV w k av bv pv) =
        limbsVal w av * limbsVal w bv % limbsVal w pv := by
  obtain ⟨-, hw, -⟩ := fpmulHolds_bounds h
  have hP : limbsVal w pv < (2 ^ w) ^ k :=
    limbsSum_lt (fun i ↦ pv[i]) fun i ↦ h.2.2.1 _ (Vector.getElem_mem i.isLt)
  obtain ⟨h1, h2⟩ := natToLimbsV_spec (p := p) hw ((Nat.mod_lt _ h.2.2.2.1).trans hP)
  refine ⟨fun x hx ↦ ?_, h2⟩
  obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp hx
  exact h1 ⟨i, hi⟩

/-- The block's quotient and output limbs divide `A·B` by `P`. -/
theorem fpMulUnsafe_divMod (h : FpmulHolds w k av bv pv) :
    limbsVal w av * limbsVal w bv =
      limbsVal w pv *
          limbsVal w (natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv)) +
        limbsVal w (EvalSt.fpMulPureV w k av bv pv) := by
  rw [(quotient_spec h).2, (fpMulPureV_spec h).2, Nat.div_add_mod]

/-- Under fpmul's step the output slots of the honest witness hold limbs below `2 ^ w` that stand
for `A·B mod P`. -/
theorem gateWitness_fpmul_output [Fact p.Prime] {a b p' : Vector ExprRef k}
    {val : ExprRef → ZMod p} (h : stepConstraint (.fpmul w k a b p') val) :
    ∃ o : Vector (ZMod p) k,
      (∀ t (ht : t < k), (gateWitness (.fpmul w k a b p') val)[
        ConstraintSystem.outputOffset (.fpmul w k a b p') + t]? = some o[t]) ∧
        (∀ x ∈ o, x.val < 2 ^ w) ∧
        limbsVal w o = limbsVal w (a.map val) * limbsVal w (b.map val) % limbsVal w (p'.map val) :=
  ⟨EvalSt.fpMulPureV w k (a.map val) (b.map val) (p'.map val),
    fun _ ht ↦ gateWitness_output (.fpmul w k a b p') val ht, fpMulPureV_spec h⟩

end Clap.SoundComplete
