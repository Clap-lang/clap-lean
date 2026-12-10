import Clap.Model.Convert.Specialised

/-!
# A reusable `ConvertsM` lemma for `Vector.ofFnM`

Building a vector of field elements position by position. The per-position hypothesis is
quantified over *every* state, which is what makes this usable: it holds for any position whose
action is a constant (`mkF`, `ofChar`, …), which is the case for every constant-vector gadget.
-/

namespace Clap.Lang

variable {p : ℕ}

section ofFnM

lemma convertsM_ofFnM
  {k}
  {f : Fin k → ClapM p (F p)}
  {vals : Vector (ZMod p) k}
  {state : ClapMState p}
  (h_f : ∀ (i : Fin k) (state' : ClapMState p),
          ConvertsM F.conversion (f i) state' vals[i] True)
:
  ConvertsM FVec.conversion (Vector.ofFnM f) state vals True
:= by
  induction' k with k h_k
  . rw [Vector.ofFnM_zero]
    apply convertsM_pure
    . have h : vals = #v[] := by grind
      rw [h]
      exact FVec.converts_empty
    . trivial
  . rw [Vector.ofFnM_succ]
    set vals_base := Vector.cast (m := k) (by trivial) vals.pop with h_vals_base_def

    have h_eq : ∀ (j : ℕ) (hj : j < k), vals_base[j]'hj = vals[j]'(by omega) := by
      intro j hj
      simp [vals_base]

    have h_vals : vals = vals_base.push vals[k] := by
      ext
      rewrite [Vector.getElem_push]
      split
      . simp [vals_base]
      . grind

    have h_ih := h_k (f := fun i ↦ f i.castSucc) (vals := vals_base)
      (by
        intro i state'
        have := h_f i.castSucc state'
        simp only [Fin.getElem_fin, Fin.val_castSucc] at this ⊢
        rwa [h_eq i.val i.isLt])

    step h_ih as base
    step (h_f (Fin.last k) base_state) as last

    apply convertsM_pure
    . have h_push := FVec.converts_push h_base h_last
      simpa [← h_vals] using h_push
    . trivial

/-- A bit vector built position by position, each position reading a context `x` (e.g. the
gadget's inputs) that converts in every state the position is run in. -/
lemma FArray.convertsM_ofFnM
  {k} {α}
  {C : Conversion p α}
  {x : α}
  {x_val : C.IdealT}
  {f : Fin k → ClapM p (FB p)}
  {g : Fin k → Bool}
  {state : ClapMState p}
  (h_x : Converts C state x x_val)
  (h_f : ∀ (i : Fin k) (state' : ClapMState p), Converts C state' x x_val →
          ConvertsM FB.conversion (f i) state' (g i) True)
:
  ConvertsM FArray.conversion (Vector.ofFnM f) state (Vector.ofFn g) True
:= by
  induction' k with k h_k generalizing state
  . rw [Vector.ofFnM_zero]
    apply convertsM_pure
    . have h : Vector.ofFn g = #v[] := by ext i hi; omega
      rw [h]
      exact FArray.converts_empty
    . trivial
  . rw [Vector.ofFnM_succ]
    have h_ih := h_k (f := fun i ↦ f i.castSucc) (g := fun i ↦ g i.castSucc) h_x
      (fun i state' h ↦ h_f i.castSucc state' h)
    step h_ih as base
    step (h_f (Fin.last k) base_state h_x) as last
    apply convertsM_pure
    . have h_vals : Vector.ofFn g = (Vector.ofFn fun i : Fin k ↦ g i.castSucc).push (g (Fin.last k)) := by
        ext i hi
        rw [Vector.getElem_push]
        split
        . simp
        . have : i = k := by omega
          subst this; simp [Fin.last]
      rw [h_vals]
      exact FArray.converts_push h_base h_last
    . trivial

end ofFnM

end Clap.Lang
