import Clap.Lang.Gate.asm

namespace Clap.Lang

variable {p : ℕ}

def FArray.asm (spec : LawfulGateSpec p)
               (inputs : FArray p spec.numInputs) : ClapM p (FArray p spec.numPublic) :=
  Lang.asm spec inputs

namespace FArray.asm

variable {spec : LawfulGateSpec p} {state : ClapMState p}
         {inputs : FArray p spec.numInputs} {bs : Vector Bool spec.numInputs}

lemma convertsM
  (f : Vector Bool spec.numInputs → Vector Bool spec.numPublic)
  (h_out : spec.outputs (bitsToZMod bs) = bitsToZMod (f bs))
  (h_prop : spec.inputProp (bitsToZMod bs))
  (h : Converts FArray.conversion state inputs bs) :
  ConvertsM
    FArray.conversion
    (FArray.asm spec inputs)
    state
    (f bs)
    True := by
  have h_asm := Lang.asm.convertsM (spec := spec) (FVec.converts_of_FArray_converts h)
  exact ⟨converts_cast h_asm.result rfl (congrArg Vector.toList h_out),
         h_asm.wellFormed,
         iff_true_intro (h_asm.constraints.mpr h_prop)⟩

end FArray.asm

end Clap.Lang
