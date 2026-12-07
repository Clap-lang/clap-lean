import Clap.SoundComplete.Gates.Basic

namespace Clap.SoundComplete

variable {p : ℕ} [Fact p.Prime] {σ σ' : HashConsSt p} {s s' w k : ℕ}
  {a b p' r : Vector ExprRef k} {rows : Array ExprRef}

/-- If the limbs have values `val` and the rows hold then fpmul's step holds and the output slots
hold the limbs of `a·b mod p'`, vacuously when the field bound fails and every row is `1`. -/
theorem fpMul_sound (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateSound Γ σ σ' s (.fpmul w k a b p') val rows := by
  sorry

/-- If the limbs have values `val`, fpmul's step holds and the slots hold the honest witness then
the rows hold. -/
theorem fpMul_complete
    (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (Γ : VarStore p) (val : ExprRef → ZMod p) :
    GateComplete Γ σ σ' s (.fpmul w k a b p') val rows := by
  sorry

/-- extends the heap and takes its slots, and its rows read the limbs and the slots. -/
theorem fpMul_valid (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ')) :
    MonotonicExt σ σ' ∧ s' = s + ConstraintSystem.gateSlots (.fpmul w k a b p') ∧
      ((∀ x ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), x < σ.size) →
        (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
          (s ≤ x ∧ x < s + ConstraintSystem.gateSlots (.fpmul w k a b p')) ∨
            ∃ e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), x ∈ ⦃e, σ⦄.varSet) := by
  sorry

/-- appends its rows to the rows it is given. -/
theorem fpMul_frame (hrun : (ConstraintSystem.fpMul #[] s w k a b p').run σ = ((r, rows, s'), σ'))
    (cs : Array ExprRef) :
    (ConstraintSystem.fpMul cs s w k a b p').run σ = ((r, cs ++ rows, s'), σ') := by
  sorry

/-- From a cache that holds the limbs' values, the witness generator writes the honest witness. -/
theorem fpMul_witness {cache : ValueCache p} {val : ExprRef → ZMod p}
    (hc : ∀ x ∈ WitnessGenerator.gateArgs (.fpmul w k a b p'), cache[x]? = some (some (val x)))
    (trace : Array (ZMod p)) :
    WitnessGenerator.fpMulUnsafe cache trace w a b p' =
      trace ++ gateWitness (.fpmul w k a b p') val := by
  have h := fpMulUnsafe_congr (cache' := valCache val (argsEnd (.fpmul w k a b p'))) #[] w a b p'
    fun e he ↦ by
      rw [get!_of_getElem? (hc e he), get!_of_getElem? (getElem?_valCache_argsEnd he)]
  rw [fpMulUnsafe_append, h, gateWitness, WitnessGenerator.gateWitness]

end Clap.SoundComplete
