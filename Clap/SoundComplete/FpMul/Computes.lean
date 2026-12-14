import Clap.SoundComplete.Gates.Basic
import Clap.SoundComplete.FpMul.Arith

/-! The honest fpmul block computes `a·b mod p'`. -/

namespace Clap.SoundComplete

open EvalSt (limbsVal FpmulHolds)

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
  exact ⟨Vector.forall_mem_iff_forall_getElem.mpr fun i hi ↦ h1 ⟨i, hi⟩, h2⟩

/-- The output limbs are below `2 ^ w` and stand for `A·B mod P`. -/
theorem fpMulPureV_spec (h : FpmulHolds w k av bv pv) :
    (∀ x ∈ EvalSt.fpMulPureV w k av bv pv, x.val < 2 ^ w) ∧
      limbsVal w (EvalSt.fpMulPureV w k av bv pv) =
        limbsVal w av * limbsVal w bv % limbsVal w pv := by
  obtain ⟨-, hw, -⟩ := fpmulHolds_bounds h
  have hP : limbsVal w pv < (2 ^ w) ^ k :=
    limbsSum_lt (fun i ↦ pv[i]) fun i ↦ h.2.2.1 _ (Vector.getElem_mem i.isLt)
  obtain ⟨h1, h2⟩ := natToLimbsV_spec (p := p) hw ((Nat.mod_lt _ h.2.2.2.1).trans hP)
  exact ⟨Vector.forall_mem_iff_forall_getElem.mpr fun i hi ↦ h1 ⟨i, hi⟩, h2⟩

/-- The block's quotient and output limbs divide `A·B` by `P`. -/
theorem fpMulUnsafe_divMod (h : FpmulHolds w k av bv pv) :
    limbsVal w av * limbsVal w bv =
      limbsVal w pv *
          limbsVal w (natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv)) +
        limbsVal w (EvalSt.fpMulPureV w k av bv pv) := by
  rw [(quotient_spec h).2, (fpMulPureV_spec h).2, Nat.div_add_mod]

end Clap.SoundComplete
