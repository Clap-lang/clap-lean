import Clap.SoundComplete.Stages.ToCs

/-! S4, `cfold`. Folding keeps the value of every assertion on traces that cover its slots. -/

namespace Clap.SoundComplete

open ConstraintSystem

universe u v

variable {p : ℕ}

/-- When the assertions read slots of `T`, folding keeps the system's satisfaction on `T`. -/
theorem cfold_sat [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : (Opt.Cfold.run cs).1.Sat T ↔ cs.Sat T := by
  sorry

/-- `mapLoop` is `map`. -/
theorem _root_.Clap.Opt.mapLoop_eq {α : Type u} {β : Type v} (as : Array α) (f : α → β) :
    Opt.mapLoop as f = as.map f := by
  sorry

/-- The passes on the constraint system keep its satisfaction on traces that cover its slots. -/
theorem runCs_sat [Fact p.Prime] (passes : Opt.Passes) {cs : ConstraintSystem p}
    {T : Array (ZMod p)} (h : cs.VarsBelow T.size) : (Opt.runCs passes cs).1.Sat T ↔ cs.Sat T := by
  unfold Opt.runCs
  split
  · exact cfold_sat h
  · exact Iff.rfl

end Clap.SoundComplete
