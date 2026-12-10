import Clap.Asm.SHA256.Gadgets.xor3_32
import Clap.Lang.Data.FArray.rotr
import Clap.Lang.Data.FArray.shr
import Clap.Asm.SHA256.spec
import Clap.Lang.Data.FArray.normalized

namespace Clap.Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

@[inherit_doc Spec.SHA256.upperSigma0]
def upperSigma0 (x : F32 p) : ClapM p (F32 p) :=
  xor3_32 (x.rotr 2) (x.rotr 13) (x.rotr 22)

@[inherit_doc Spec.SHA256.upperSigma1]
def upperSigma1 (x : F32 p) : ClapM p (F32 p) :=
  xor3_32 (x.rotr 6) (x.rotr 11) (x.rotr 25)

@[inherit_doc Spec.SHA256.lowerSigma0]
def lowerSigma0 (x : F32 p) : ClapM p (F32 p) := do
  xor3_32 (x.rotr 7) (x.rotr 18) (←FArray.shr x 3)

@[inherit_doc Spec.SHA256.lowerSigma1]
def lowerSigma1 (x : F32 p) : ClapM p (F32 p) := do
  xor3_32 (x.rotr 17) (x.rotr 19) (←FArray.shr x 10)

variable {state : ClapMState p} {x : F32 p} {x_val : BitVec 32}

lemma upperSigma0.convertsM (h : FArray.NormalizedWithValues state x x_val) :
  ConvertsM FArray.conversion (upperSigma0 x) state
    (Spec.SHA256.upperSigma0 x_val).toBits True := by
  unfold Spec.SHA256.upperSigma0
  exact xor3_32.convertsM (by simpa using FArray.converts_rotr (n := 2) h)
    (by simpa using FArray.converts_rotr (n := 13) h) (by simpa using FArray.converts_rotr (n := 22) h)

lemma upperSigma1.convertsM (h : FArray.NormalizedWithValues state x x_val) :
  ConvertsM FArray.conversion (upperSigma1 x) state
    (Spec.SHA256.upperSigma1 x_val).toBits True := by
  unfold Spec.SHA256.upperSigma1
  exact xor3_32.convertsM (by simpa using FArray.converts_rotr (n := 6) h)
    (by simpa using FArray.converts_rotr (n := 11) h) (by simpa using FArray.converts_rotr (n := 25) h)

lemma lowerSigma0.convertsM (h : FArray.NormalizedWithValues state x x_val) :
  ConvertsM FArray.conversion (lowerSigma0 x) state
    (Spec.SHA256.lowerSigma0 x_val).toBits True := by
  unfold Spec.SHA256.lowerSigma0
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  unfold lowerSigma0
  dsimp only [FArray.NormalizedWithValues] at h
  step FArray.shr.convertsM h as s
  apply convertsM_of_convertsM (xor3_32.convertsM (by simpa using FArray.converts_rotr (n := 7) h)
    (by simpa using FArray.converts_rotr (n := 18) h) (by simpa using h_s)) rfl
  simp

lemma lowerSigma1.convertsM (h : FArray.NormalizedWithValues state x x_val) :
  ConvertsM FArray.conversion (lowerSigma1 x) state
    (Spec.SHA256.lowerSigma1 x_val).toBits True := by
  unfold Spec.SHA256.lowerSigma1
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  unfold lowerSigma1
  dsimp only [FArray.NormalizedWithValues] at h
  step FArray.shr.convertsM h as s
  apply convertsM_of_convertsM (xor3_32.convertsM (by simpa using FArray.converts_rotr (n := 17) h)
    (by simpa using FArray.converts_rotr (n := 19) h) (by simpa using h_s)) rfl
  simp

end Clap.Lang
