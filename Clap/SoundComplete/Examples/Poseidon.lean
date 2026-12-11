import Clap.Examples.PoseidonProgram
import Clap.SoundComplete.Program.Models

/-! `poseidonProgram` as a whole program, from its allocator's layout and `PoseidonCircuitSpec`.
The theorems rest on `poseidon.convertsM`, which is left unproved on purpose. -/

namespace Clap

open Lang Lang.Poseidon SoundComplete

namespace poseidonProgram

/-- The conversion of the input lays the vector and then the claimed hash. -/
abbrev conv (k : ℕ) : Conversion Primes.bn254 (Vector (F Primes.bn254) k × F Primes.bn254) :=
  FVec.conversion.prod F.conversion

/-- The allocator lays out the vector and then the claimed hash. -/
theorem laysOut (k : ℕ) : (poseidonProgram k).LaysOut (conv k) :=
  laysOut_of_spec <| (allocLays_mkInputVectorF k 0 _).bind fun _ ⟨_, _⟩ _ ⟨hk, hv⟩ ↦
    (allocLays_mkInputF _ _).bind fun _ ⟨_, _⟩ hx ⟨_, hf⟩ ↦
      .pure ((hv.mono hx).append (hk ▸ hf))

/-- The model's constraints of the program say that the claim is the hash of the vector. -/
theorem models (k : ℕ) :
    (poseidonProgram k).Models (conv k).conversion fun v ↦ poseidonSpec v.1 = v.2 :=
  models_of_convertsM (laysOut k) fun h ↦
    PoseidonCircuitSpec (Conversion.prod.converts_snd h (by simp))
      fun i ↦ FVec.converts_getElem (Conversion.prod.converts_fst h (by simp)) i.2

end poseidonProgram

/-- The spec of a cast vector is the spec of the vector. -/
theorem poseidonSpec_cast {m n : ℕ} (h : m = n) (v : Vector (ZMod Primes.bn254) m) :
    poseidonSpec (v.cast h) = poseidonSpec v := by
  subst h
  rfl

-- the requested end-to-end spec
theorem odysseus
  {k}
  {input : Vector (ZMod Primes.bn254) (k + 1)} :
  (poseidonProgram k).getConstraints input ↔
  letI inputInit := input.take k
  letI inputLast := input.back!
  poseidonSpec inputInit = inputLast
:= by
  have hk : min k (k + 1) = k := by omega
  have hv : ((input.take k).cast hk).toList ++ [input.back!] = input.toList := by
    obtain ⟨⟨l⟩, hl⟩ := input
    simp only [List.size_toArray] at hl
    simp [Vector.back!, Array.back!, hl]
    have hne : l ≠ [] := by rintro rfl; simp at hl
    conv_rhs => rw [← List.dropLast_concat_getLast hne]
    simp [List.getLast_eq_getElem, hl]
  refine (poseidonProgram.models k input ((input.take k).cast hk, input.back!) hv).trans ?_
  show poseidonSpec ((input.take k).cast hk) = input.back! ↔ _
  rw [poseidonSpec_cast]

end Clap
