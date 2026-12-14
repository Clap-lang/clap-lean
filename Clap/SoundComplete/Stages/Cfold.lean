import Clap.SoundComplete.Stages.ToCs
import Clap.SoundComplete.Stages.CfoldLemmas

/-! S4, `cfold`. Folding keeps the value of every assertion on traces that cover its slots. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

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
  split
  · exact cfold_sat h
  · exact Iff.rfl

end Clap.SoundComplete
