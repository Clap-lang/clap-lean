import Clap.SoundComplete.Stages.ToCs
import Clap.SoundComplete.Stages.CfoldLemmas

/-! S4, `cfold`. Folding keeps the value of every assertion on traces that cover its slots. -/

namespace Clap.SoundComplete

open ConstraintSystem

universe u v

variable {p : ℕ}

/-- When the assertions read slots of `T`, folding keeps the system's satisfaction on `T`. -/
theorem cfold_sat [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : (Opt.Cfold.run cs).1.Sat T ↔ cs.Sat T := by
  exact Opt.Cfold.run_sat h

/-- `mapLoop` is `map`. -/
theorem _root_.Clap.Opt.mapLoop_eq {α : Type u} {β : Type v} (as : Array α) (f : α → β) :
    Opt.mapLoop as f = as.map f := by
  have h := Opt.foldIdx_induction (as := as) (init := (.emptyWithCapacity as.size : Array β))
    (f := fun out a _ ↦ out.push (f a)) (fun i out ↦ out.toList = (as.toList.take i).map f)
    (by simp) fun i hi out hout ↦ by simp [hout, List.take_add_one, hi]
  rw [Opt.mapLoop, ← Array.toList_inj, h, List.take_of_length_le (by simp), Array.toList_map]

/-- The passes on the constraint system keep its satisfaction on traces that cover its slots. -/
theorem runCs_sat [Fact p.Prime] (passes : Opt.Passes) {cs : ConstraintSystem p}
    {T : Array (ZMod p)} (h : cs.VarsBelow T.size) : (Opt.runCs passes cs).1.Sat T ↔ cs.Sat T := by
  unfold Opt.runCs
  split
  · exact cfold_sat h
  · exact Iff.rfl

end Clap.SoundComplete
