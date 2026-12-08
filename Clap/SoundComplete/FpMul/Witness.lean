import Clap.SoundComplete.Gates.Witness

/-! The witness generator's fpmul block makes the gate's rows hold. -/

namespace Clap.SoundComplete

open WitnessGenerator (runStep)
open EvalSt (stepConstraint)

variable {p : ℕ} {σ σ' σw : HashConsSt p} {trace : Array (ZMod p)} {cache : ValueCache p}
  {done i w k s' : ℕ} {a b p' r : Vector ExprRef k} {rows : Array ExprRef} {Γ : VarStore p}
  {val : ExprRef → ZMod p}

/-- The block `runStep` appends for an fpmul gate satisfies the gate's rows under a store that
holds the new trace. -/
theorem runStep_fpmul_rows [Fact p.Prime]
    (hrun : (ConstraintSystem.fpMul #[] trace.size w k a b p').run σ = ((r, rows, s'), σ'))
    (hc : ∀ e ∈ Gate.args (.fpmul w k a b p'),
      (stepCache σw trace cache done (.fpmul w k a b p'))[e]? = some (some (val e)))
    (hop : OperandsEval Γ σ (.fpmul w k a b p') val)
    (hstep : stepConstraint (.fpmul w k a b p') val)
    (hΓ : ∀ j (hj : j < (trace ++ gateWitness (.fpmul w k a b p') val).size),
      Γ[j]? = some (trace ++ gateWitness (.fpmul w k a b p') val)[j]) :
    (runStep (cache, done, trace) (.fpmul w k a b p', i)).run.run σw =
        (.ok (stepCache σw trace cache done (.fpmul w k a b p'),
          max done (argsEnd (.fpmul w k a b p')), trace ++ gateWitness (.fpmul w k a b p') val),
          σw) ∧
      RowsHold Γ σ' rows := by
  refine ⟨runStep_witness hc, fpMul_complete hrun Γ val hop hstep ?_⟩
  have h0 : SlotsHold Γ 0 (trace ++ gateWitness (.fpmul w k a b p') val) := fun j hj ↦ by
    rw [Nat.zero_add]
    exact hΓ j hj
  simpa using (slotsHold_append.mp h0).2

end Clap.SoundComplete
