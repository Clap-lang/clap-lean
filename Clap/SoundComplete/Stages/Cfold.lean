import Clap.SoundComplete.Stages.ToCs
import Clap.SoundComplete.Stages.CfoldLemmas
import Clap.SoundComplete.Stages.InlineCs

/-! S4, `cfold` and pre-lowering `inline`. Both passes keep satisfaction on traces covering all slots. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-- Folding keeps every assertion within the same slot bound. -/
theorem cfold_varsBelow [Fact p.Prime] {cs : ConstraintSystem p} {m : ℕ}
    (h : cs.VarsBelow m) : (Opt.Cfold.run cs).1.VarsBelow m := by
  unfold Opt.Cfold.run
  dsimp only
  split_ifs
  · obtain ⟨hsize, hinv⟩ := Opt.Cfold.foldHeap_spec cs.σ
    rcases hf : Opt.Cfold.foldHeap cs.σ with ⟨refs, heap, origins⟩
    rw [hf] at hsize hinv
    dsimp only at hsize hinv ⊢
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Opt.mem_mapLoop.mp he'
    obtain ⟨hlt, hvars⟩ := h e he
    have heRef : e < refs.size := by rw [hsize]; exact hlt
    rw [Array.getElem?_eq_getElem heRef, Option.getD_some]
    let T : Array (ZMod p) := Array.replicate m 0
    have hT : ∀ v, v ∈ traceStore T ↔ v < m := fun v ↦ by
      rw [mem_traceStore_iff, Array.size_replicate]
    have hsome : ([traceStore T, cs.σ | e]).isSome := by
      rw [eval_isSome_iff hlt]
      intro v hv
      exact (hT v).mpr (hvars hv)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hx' := hinv.value (traceStore T) e heRef x hx
    refine ⟨hinv.lt e heRef, fun v hv ↦ ?_⟩
    have hsome' : ([traceStore T, heap | refs[e]]).isSome := by rw [hx']; rfl
    exact (hT v).mp ((eval_isSome_iff (hinv.lt e heRef)).mp hsome' v hv)
  · exact h

/-- When the assertions read slots of `T`, folding keeps the system's satisfaction on `T`. -/
theorem cfold_sat [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : (Opt.Cfold.run cs).1.Sat T ↔ cs.Sat T := by
  unfold Opt.Cfold.run
  dsimp only
  split_ifs
  · obtain ⟨hsize, hinv⟩ := Opt.Cfold.foldHeap_spec cs.σ
    rcases hf : Opt.Cfold.foldHeap cs.σ with ⟨refs, heap, origins⟩
    rw [hf] at hsize hinv
    dsimp only at hsize hinv ⊢
    unfold ConstraintSystem.Sat
    have key : ∀ e ∈ cs.eq0s,
        [traceStore T, heap|refs[e]?.getD 0] = [traceStore T, cs.σ|e] := by
      intro e he
      obtain ⟨hlt, hvars⟩ := h e he
      have hsome : ([traceStore T, cs.σ|e]).isSome := by
        rw [eval_isSome_iff hlt]
        intro v hv
        exact mem_traceStore_iff.mpr (hvars hv)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have he' : e < refs.size := by rw [hsize]; exact hlt
      rw [Array.getElem?_eq_getElem he', Option.getD_some, hx]
      exact hinv.value _ e he' x hx
    constructor
    · intro hs e he
      rw [← key e he]
      exact hs _ (Opt.mem_mapLoop.mpr ⟨e, he, rfl⟩)
    · intro hs e' he'
      obtain ⟨e, he, rfl⟩ := Opt.mem_mapLoop.mp he'
      rw [key e he]
      exact hs e he
  · exact Iff.rfl

/-- The passes on the constraint system keep its satisfaction on traces that cover its slots. -/
theorem runCs_sat [Fact p.Prime] (passes : Opt.Passes) {cs : ConstraintSystem p}
    {T : Array (ZMod p)} (h : cs.VarsBelow T.size) : (Opt.runCs passes cs).1.Sat T ↔ cs.Sat T := by
  unfold Opt.runCs
  dsimp only
  cases passes.cfold <;> cases passes.inline
  · exact Iff.rfl
  · exact inlineCs_sat h
  · exact cfold_sat h
  · exact (inlineCs_sat (cfold_varsBelow h)).trans (cfold_sat h)

/-- Constant folding is sound on traces covering the input variables. -/
theorem cfold_sound [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : (Opt.Cfold.run cs).1.Sat T → cs.Sat T :=
  (cfold_sat h).mp

/-- Constant folding is complete on traces covering the input variables. -/
theorem cfold_complete [Fact p.Prime] {cs : ConstraintSystem p} {T : Array (ZMod p)}
    (h : cs.VarsBelow T.size) : cs.Sat T → (Opt.Cfold.run cs).1.Sat T :=
  (cfold_sat h).mpr

/-- The pre-lowering passes are sound on traces covering the input variables. -/
theorem runCs_sound [Fact p.Prime] (passes : Opt.Passes) {cs : ConstraintSystem p}
    {T : Array (ZMod p)} (h : cs.VarsBelow T.size) :
    (Opt.runCs passes cs).1.Sat T → cs.Sat T :=
  (runCs_sat passes h).mp

/-- The pre-lowering passes are complete on traces covering the input variables. -/
theorem runCs_complete [Fact p.Prime] (passes : Opt.Passes) {cs : ConstraintSystem p}
    {T : Array (ZMod p)} (h : cs.VarsBelow T.size) :
    cs.Sat T → (Opt.runCs passes cs).1.Sat T :=
  (runCs_sat passes h).mpr

end Clap.SoundComplete
