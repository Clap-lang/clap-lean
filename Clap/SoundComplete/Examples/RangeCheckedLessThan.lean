import Clap.Examples.RangeCheckedLessThan
import Clap.SoundComplete.Program.Models

/-! `rangeCheckedLessThanProgram` as a whole program, from its allocator's layout and
`rangeCheckedLessThan.convertsM`. -/

namespace Clap.rangeCheckedLessThanProgram

open Lang SoundComplete

variable {p : ℕ}

/-- The allocator lays out `a` and then `b`. -/
theorem laysOut (w : ℕ) : (rangeCheckedLessThanProgram (p := p) w).LaysOut FPair.conversion :=
  laysOut_of_spec <| (allocLays_mkInputF 0 _).bind fun _ _ _ ⟨hk, ha⟩ ↦
    (allocLays_mkInputF _ _).bind fun _ _ hx ⟨_, hb⟩ ↦ .pure ((ha.mono hx).append (hk ▸ hb))

/-- The model's constraints of the program say that both inputs fit in `w` bits and the first is
less than the second. -/
theorem models [p.AtLeastTwo] {w : ℕ} (hw : lessThan.OffsetFits p w) :
    (rangeCheckedLessThanProgram (p := p) w).Models FPair.conversion.conversion
      fun v ↦ v.1.val < 2 ^ w ∧ v.2.val < 2 ^ w ∧ v.1.val < v.2.val :=
  models_of_convertsM (laysOut w) fun h ↦
    rangeCheckedLessThan.convertsM (FPair.converts_fst h) (FPair.converts_snd h) hw

/-- The program's constraint system holds at `input` exactly when both inputs fit in `w` bits
and the first is less than the second. There is no hypothesis on `input`. -/
theorem getConstraints_iff [p.AtLeastTwo] {w : ℕ} (hw : lessThan.OffsetFits p w)
    {input : Vector (ZMod p) 2} :
    (rangeCheckedLessThanProgram w).getConstraints input ↔
      input[0].val < 2 ^ w ∧ input[1].val < 2 ^ w ∧ input[0].val < input[1].val :=
  models hw input (input[0], input[1]) (toList_eq_pair input)

end Clap.rangeCheckedLessThanProgram
