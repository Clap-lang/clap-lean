import Clap.Compiler.Opt.UnionFind
import Clap.Model.Ref.ToWg
import Clap.SoundComplete.Gates.Witness

/-! `evalGate` before `WitnessGenerator.gateWitness`, verbatim but for the names `evalGateRef` and
`runStepRef`, and the proof that it gives the same values on every gate but fpmul. -/

namespace Clap.Opt.UnionFind

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The values the witness step of `gate` gives when its operands hold these constants. -/
def evalGateRef (σ : HashConsSt p) (gate : Gate) (values : List (ExprRef × ZMod p)) :
    Option (Array (ZMod p)) :=
  let hi := values.foldl (fun m (r, _) ↦ max m (r + 1)) 0
  let cache : ValueCache p := values.foldl (fun c (r, v) ↦ c.set! r (some v)) (.replicate hi none)
  -- The fpmul step reads constants it makes, which can sit below its operands.
  let done := match gate with
    | .fpmul .. => 0
    | _ => hi
  match ((WitnessGenerator.runStepRef (cache, done, #[]) (gate, 0)).run.run σ).1 with
  | .ok (_, _, trace) => some trace
  | .error _ => none

open SoundComplete in
/-- With every operand below `hi` and held by the cache, `runStep` from `hi` writes the witness. -/
theorem runStep_seed (σ : HashConsSt p) {g : Gate} {c : ValueCache p} {hi : ℕ}
    {val : ExprRef → ZMod p} (hc : ∀ e ∈ WitnessGenerator.gateArgs g, c[e]? = some (some (val e)))
    (hlt : ∀ e ∈ WitnessGenerator.gateArgs g, e < hi) :
    (WitnessGenerator.runStep (c, hi, #[]) (g, 0)).run.run σ =
      (.ok (c, max hi (argsEnd g), #[] ++ gateWitness g val), σ) := by
  have hany : (WitnessGenerator.gateArgs g).any (fun e ↦ (c[e]?).join.isNone) = false :=
    List.any_eq_false.mpr fun e he ↦ by rw [hc e he]; simp
  have hs : stepCache σ #[] c hi g = c := by
    simp only [stepCache, fillCache_empty σ #[] c (argsEnd_le hlt), hany, Bool.false_eq_true,
      if_false]
  have h := runStep_witness (cache := c) (done := hi) (trace := #[]) (i := 0) (σ := σ) (g := g)
    (val := val) (by rw [hs]; exact hc)
  rwa [hs] at h

open SoundComplete in
/-- unionFind's old step gives the new one on every gate but fpmul. -/
theorem evalGateRef_eq_evalGate (σ : HashConsSt p) {g : Gate} {values : List (ExprRef × ZMod p)}
    {val : ExprRef → ZMod p} (hg : ∀ w k a b p', g ≠ .fpmul w k a b p')
    (hv : ∀ x ∈ values, x.2 = val x.1)
    (hargs : ∀ e ∈ WitnessGenerator.gateArgs g, ∃ v, (e, v) ∈ values) :
    evalGateRef σ g values = some (evalGate g values) := by
  rw [evalGate_eq_gateWitness hv hargs]
  have hval : ∀ e ∈ WitnessGenerator.gateArgs g, ∀ x ∈ values, x.1 = e → x.2 = val e :=
    fun _ _ x hx hxe ↦ by rw [← hxe]; exact hv x hx
  cases g with
  | fpmul w k a b p' => exact absurd rfl (hg w k a b p')
  | _ =>
    unfold evalGateRef
    dsimp only
    rw [WitnessGenerator.runStepRef_eq_runStep _ _ _ hg, runStep_seed σ (val := val) ?hc ?hlt]
    · rw [Array.empty_append]
    case hc =>
      intro e he
      obtain ⟨v, hev⟩ := hargs e he
      exact getElem?_seed _ (fun _ _ _ ↦ rfl) _ (hval e he) _
        (by rw [Array.size_replicate]; exact lt_foldl_max _ (fun _ _ _ ↦ rfl) 0 _ _ hev)
        (.inl ⟨_, hev, rfl⟩)
    case hlt =>
      intro e he
      obtain ⟨v, hev⟩ := hargs e he
      exact lt_foldl_max _ (fun _ _ _ ↦ rfl) 0 _ _ hev

end Clap.Opt.UnionFind
