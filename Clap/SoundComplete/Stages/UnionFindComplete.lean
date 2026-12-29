import Clap.SoundComplete.Stages.UnionFindSound

/-! Forms of `unionFind` worth their wires, and its completeness given the gate sweep. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Forms worth their wires -/

/-- Every form in `forms` is worth its wire under `w`. -/
def _root_.Clap.Opt.UnionFind.Fixes [Fact p.Prime] (w : ℕ → ZMod p)
    (forms : Array (Option (Coefficients p))) : Prop :=
  ∀ (i : ℕ) (f : Coefficients p), forms[i]?.join = some f → evalCoeffs w f = w i

/-- Writing at wire `v` a form worth `w v` keeps `Fixes`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.set [Fact p.Prime] {w : ℕ → ZMod p}
    {forms : Array (Option (Coefficients p))} (h : Opt.UnionFind.Fixes w forms) {v : ℕ}
    {f : Coefficients p} (hf : evalCoeffs w f = w v) :
    Opt.UnionFind.Fixes w (forms.set! v (some f)) :=
  forall_join_set! (Q := fun i f ↦ evalCoeffs w f = w i) h hf

/-- Under `Fixes`, the form of wire `j`, or `j` itself when it has none, is worth `w j`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.getD [Fact p.Prime] {w : ℕ → ZMod p}
    {forms : Array (Option (Coefficients p))} (h : Opt.UnionFind.Fixes w forms) (j : ℕ) :
    evalCoeffs w ((forms[j]?.join).getD [(j, 1)]) = w j := by
  cases hf : forms[j]?.join with
  | none => rw [Option.getD_none, evalCoeffs_wire]
  | some f =>
    rw [Option.getD_some]
    exact h j f hf

/-- Under `Fixes`, `θ.coeffs a` is worth `a`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.evalCoeffs_coeffs [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (a : Coefficients p) :
    evalCoeffs w (θ.coeffs a) = evalCoeffs w a := by
  have hap : (fun i ↦ evalCoeffs w (θ.apply i)) = w := funext h.getD
  rw [Opt.UnionFind.evalCoeffs_coeffs, hap]

/-! ### Resolving forms -/

/-- `find.go` keeps `Fixes` when `one` is 1, for any stack and fuel. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.find_go [Fact p.Prime] {w : ℕ → ZMod p} :
    ∀ (fuel : ℕ) (forms : Array (Option (Coefficients p))) (stack : List (ℕ × Bool)),
      Opt.UnionFind.Fixes w forms →
        Opt.UnionFind.Fixes w (Opt.UnionFind.Subst.find.go 1 forms stack fuel) :=
  Opt.UnionFind.Subst.find_go_inv 1 fun forms v f h hf ↦ by
    refine h.set ?_
    rw [evalCoeffs_eq_termsValue, Opt.UnionFind.termsValue_substCoeffs,
      termsValue_congr (g := w) fun t _ ↦ ?_, ← evalCoeffs_eq_termsValue]
    · exact h v f hf
    · exact (evalCoeffs_eq_termsValue w _).symm.trans (h.getD t.1)

/-- `find` keeps `Fixes`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.find [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (i : ℕ) :
    Opt.UnionFind.Fixes w (θ.find i).forms :=
  Opt.UnionFind.Subst.find_inv Opt.UnionFind.Fixes.find_go h i

/-- `resolveCoeffs` keeps `Fixes`, and its form is canonical and worth `a`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.resolveCoeffs [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (a : Coefficients p) :
    Opt.UnionFind.Fixes w (θ.resolveCoeffs a).2.forms ∧
      evalCoeffs w (θ.resolveCoeffs a).1 = evalCoeffs w a ∧
      ∃ L, (θ.resolveCoeffs a).1 = Opt.canonical L := by
  unfold Opt.UnionFind.Subst.resolveCoeffs
  dsimp only
  have hθ := List.foldlRecOn
    (motive := fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Fixes w θ'.forms) a _ h
    fun θ' h' t _ ↦ h'.find t.1
  refine ⟨hθ, hθ.evalCoeffs_coeffs a, ?_⟩
  unfold Opt.UnionFind.Subst.coeffs
  split
  · exact ⟨_, rfl⟩
  · exact ⟨a, rfl⟩

/-! ### Solving an equality that holds -/

/-- `solve` keeps `Fixes` when `d` is canonical and worth 0. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.solve [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (k cap : ℕ)
    (uses mulUses : Array ℕ) {d : Coefficients p} (hd : ∃ L, d = Opt.canonical L)
    (h0 : evalCoeffs w d = 0) :
    Opt.UnionFind.Fixes w (θ.solve k cap uses mulUses d).1.forms := by
  rcases θ.solve_cases k cap uses mulUses d with he | ⟨v, c, hmem, -, he⟩ <;> rw [he]
  · exact h
  · refine h.set ?_
    obtain ⟨L, rfl⟩ := hd
    have hc : c ≠ 0 := ne_zero_of_mem_canonical (v, c) hmem
    have hsplit := termsValue_eq_mul_add_filter (f := w) (sortedCoeffs_canonical L) hmem
    rw [← evalCoeffs_eq_termsValue, h0] at hsplit
    rw [evalCoeffs_eq_termsValue, termsValue_scaled]
    have hrest : termsValue w ((Opt.canonical L).filter (·.1 != v)) = -(c * w v) :=
      (neg_eq_of_add_eq_zero_right hsplit.symm).symm
    rw [hrest, neg_mul_neg, ← mul_assoc, inv_mul_self_of_ne_zero hc, one_mul]

/-- `union` keeps `Fixes` when `d` is worth 0. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.union [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (k cap : ℕ)
    (uses mulUses : Array ℕ) {d : Coefficients p} (h0 : evalCoeffs w d = 0) :
    Opt.UnionFind.Fixes w (θ.union k cap uses mulUses d).1.forms := by
  unfold Opt.UnionFind.Subst.union
  obtain ⟨h1, h2, h3⟩ := h.resolveCoeffs d
  rcases hr : θ.resolveCoeffs d with ⟨d', θ'⟩
  rw [hr] at h1 h2 h3
  exact h1.solve k cap uses mulUses h3 (h2.trans h0)

/-- `addAll` keeps `Fixes` when every equality is worth 0. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.addAll [Fact p.Prime] {w : ℕ → ZMod p} {k : ℕ}
    {acc : Opt.UnionFind.Subst p × Bool} (h : Opt.UnionFind.Fixes w acc.1.forms)
    {eqs : Array (Coefficients p)} (he : ∀ e ∈ eqs, evalCoeffs w e = 0) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.addAll k acc eqs).1.forms :=
  Opt.UnionFind.addAll_inv h fun _ e he' h' ↦ h'.union k 1 #[] #[] (he e he')

/-! ### The row sweeps and the rounds -/

/-- `visit` keeps `Fixes` when ONE is 1 and `q` holds. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.visit [Fact p.Prime] {w : ℕ → ZMod p} {k : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (h0 : w 0 = 1) (cap : ℕ)
    (occs mulOccs : Array ℕ) {q : NormalQuadratic p} (hq : q.Holds w) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.visit k cap occs mulOccs θ q).1.forms := by
  obtain ⟨h1, hA, -⟩ := h.resolveCoeffs q.A
  obtain ⟨h2, hB, -⟩ := h1.resolveCoeffs q.B
  unfold Opt.UnionFind.visit
  dsimp only
  split
  · exact h2
  · rename_i L hL
    obtain ⟨h3, hd, hc⟩ := h2.resolveCoeffs L
    have hL0 : evalCoeffs w L = 0 := by
      unfold NormalQuadratic.Holds at hq
      simp only [evalCoeffs_eq_termsValue] at hA hB hq ⊢
      rw [termsValue_linearForm? h0 hL, hA, hB, hq, sub_self]
    have hs := h3.solve k cap occs mulOccs hc (hd.trans hL0)
    split
    · rename_i θ' heq
      rw [heq] at hs
      exact hs
    · rename_i θ' heq
      rw [heq] at hs
      exact hs

/-- `sweep` keeps `Fixes` when ONE is 1 and every row holds. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.sweep [Fact p.Prime] {w : ℕ → ZMod p} {rows : Opt.Rows p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (h0 : w 0 = 1)
    (hrows : ∀ q ∈ rows.rows, q.Holds w) (cap : ℕ) (occs mulOccs : Array ℕ)
    (seen : Array (Option (List ℕ))) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.sweep rows cap occs mulOccs θ seen).1.forms :=
  Opt.UnionFind.sweep_inv (fun u mu _ q hq h' ↦ h'.visit h0 cap u mu (hrows q hq)) occs mulOccs h seen

/-- Value of a canonical homogeneous quadratic key under `w`. -/
def _root_.Clap.Opt.QuadKey.eval (w : ℕ → ZMod p) : Opt.QuadKey p → ZMod p
  | .poly P => termsValue (fun m ↦ w m.1 * w m.2) P
  | .quad A B => termsValue w (unkey A) * termsValue w (unkey B)

/-- When ONE is 1 and `A * B = C` holds, `quadEntry?` returns a form worth its quadratic key. -/
theorem evalCoeffs_of_quadEntry? [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    {A B C : Coefficients p} (hq : evalCoeffs w A * evalCoeffs w B = evalCoeffs w C)
    {qk : Opt.QuadKey p} {Lm : Coefficients p} (h : Opt.quadEntry? A B C = some (qk, Lm)) :
    evalCoeffs w Lm = qk.eval w := by
  simp only [evalCoeffs_eq_termsValue] at hq ⊢
  have hhom : termsValue w (Opt.splitConst A).2 * termsValue w (Opt.splitConst B).2 =
      termsValue w (Opt.quadRHS (Opt.splitConst A).1 (Opt.splitConst A).2
        (Opt.splitConst B).1 (Opt.splitConst B).2 C) :=
    (termsValue_mul_eq_iff_quadRHS h0 A B C).mpr hq
  have hsc : ∀ (u : ZMod p) (L : Coefficients p),
      termsValue w (if (u.val == 1) = true then L else Opt.scaled u L) = u * termsValue w L := by
    intro u L
    split
    · rename_i h1
      have hu : u = 1 := ZMod.val_injective p (by rw [ZMod.val_one]; exact beq_iff_eq.mp h1)
      rw [hu, one_mul]
    · rw [termsValue_scaled]
  unfold Opt.quadEntry? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [Opt.QuadKey.eval, termsValue_monic, termsValue_poly_mul, hsc, hhom]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hsc, ← hhom]
      split
      · simp only [Opt.QuadKey.eval, unkey_key, termsValue_monic]
        ring
      · simp only [Opt.QuadKey.eval, unkey_key, termsValue_monic]
        ring

/-- `quadVisit` keeps `Fixes` and the value invariant on `seen` when ONE is 1 and `q` holds. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.quadVisit [Fact p.Prime] {w : ℕ → ZMod p} {k : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (h0 : w 0 = 1) (cap : ℕ)
    (occs mulOccs : Array ℕ) {seen : Std.HashMap (Opt.QuadKey p) (Coefficients p)}
    (hseen : ∀ (qk : Opt.QuadKey p) (L₀ : Coefficients p), seen[qk]? = some L₀ → evalCoeffs w L₀ = qk.eval w)
    {q : NormalQuadratic p} (hq : q.Holds w) :
    let r := Opt.UnionFind.quadVisit k cap occs mulOccs θ seen q
    Opt.UnionFind.Fixes w r.1.forms ∧
      ∀ (qk : Opt.QuadKey p) (L₀ : Coefficients p), r.2.2.2.1[qk]? = some L₀ → evalCoeffs w L₀ = qk.eval w := by
  obtain ⟨h1, hA, -⟩ := h.resolveCoeffs q.A
  obtain ⟨h2, hB, -⟩ := h1.resolveCoeffs q.B
  unfold Opt.UnionFind.quadVisit
  dsimp only
  split
  · exact ⟨h2, hseen⟩
  · obtain ⟨h3, hC, -⟩ := h2.resolveCoeffs q.C
    split
    · exact ⟨h3, hseen⟩
    · rename_i qk Lm hent
      have hLm : evalCoeffs w Lm = qk.eval w :=
        evalCoeffs_of_quadEntry? h0 (by unfold NormalQuadratic.Holds at hq; rw [hA, hB, hC, hq]) hent
      split
      · refine ⟨h3, fun qk' L' h' ↦ ?_⟩
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · rename_i heq
          obtain rfl := Option.some.inj h'
          rw [← eq_of_beq heq]
          exact hLm
        · exact hseen qk' L' h'
      · rename_i L₀ hL₀
        have hL₀' : evalCoeffs w L₀ = qk.eval w := hseen qk L₀ hL₀
        obtain ⟨h4, hd, hc⟩ := h3.resolveCoeffs (Lm ++ Opt.negated L₀)
        split
        · exact ⟨h4, hseen⟩
        · have hdiff : evalCoeffs w (Lm ++ Opt.negated L₀) = 0 := by
            simp only [evalCoeffs_eq_termsValue] at hLm hL₀' ⊢
            rw [termsValue_append, termsValue_negated, hLm, hL₀', add_neg_cancel]
          have hs := h4.solve k cap occs mulOccs hc (hd.trans hdiff)
          split
          · rename_i θ' heq
            rw [heq] at hs
            exact ⟨hs, hseen⟩
          · rename_i θ' heq
            rw [heq] at hs
            exact ⟨hs, hseen⟩

/-- `quadSweep` keeps `Fixes` when ONE is 1 and every row holds. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.quadSweep [Fact p.Prime] {w : ℕ → ZMod p}
    {rows : Opt.Rows p} {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms)
    (h0 : w 0 = 1) (hrows : ∀ q ∈ rows.rows, q.Holds w) (cap : ℕ) (occs mulOccs : Array ℕ) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.quadSweep rows cap occs mulOccs θ).1.forms :=
  Opt.UnionFind.quadSweep_inv (fun qk L₀ ↦ evalCoeffs w L₀ = qk.eval w)
    (fun u mu _ _ q hq h' hseen ↦ h'.quadVisit h0 cap u mu hseen (hrows q hq)) occs mulOccs h

/-- `flatten` keeps `Fixes`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.flatten [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) :
    Opt.UnionFind.Fixes w θ.flatten.forms :=
  foldRange_inv (fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Fixes w θ'.forms) h
    fun i _ _ h' ↦ h'.find i

/-- `build.go` keeps `Fixes` when ONE is 1, every row holds and the gate sweep keeps it. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.build_go [Fact p.Prime] {w : ℕ → ZMod p}
    {circuit : Circuit} {σ : HashConsSt p} {rows : Opt.Rows p} (h0 : w 0 = 1)
    (hrows : ∀ q ∈ rows.rows, q.Holds w)
    (hg : ∀ θ : Opt.UnionFind.Subst p, Opt.UnionFind.Fixes w θ.forms →
      Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1.forms) :
    ∀ (n : ℕ) (occs mulOccs : Array ℕ) (θ : Opt.UnionFind.Subst p)
      (eqs elims : Array (Option (List ℕ))),
      Opt.UnionFind.Fixes w θ.forms →
        Opt.UnionFind.Fixes w (Opt.UnionFind.build.go circuit σ rows n occs mulOccs θ eqs elims).forms :=
  Opt.UnionFind.build_go_inv hg (fun cap u mu _ seen h ↦ h.sweep h0 hrows cap u mu seen)
    (fun cap u mu _ h ↦ h.quadSweep h0 hrows cap u mu) (fun _ h ↦ h.flatten)

/-- `build` gives forms with `Fixes` when ONE is 1, every row holds and the gate sweep keeps it. -/
theorem _root_.Clap.Opt.UnionFind.fixes_build [Fact p.Prime] {w : ℕ → ZMod p} {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (h0 : w 0 = 1) (hrows : ∀ q ∈ rows.rows, q.Holds w)
    (hg : ∀ θ : Opt.UnionFind.Subst p, Opt.UnionFind.Fixes w θ.forms →
      Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1.forms) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.build circuit σ rows).forms := by
  unfold Opt.UnionFind.build
  refine Opt.UnionFind.Fixes.build_go h0 hrows hg _ _ _ _ _ _ fun i f hf ↦ ?_
  rw [Array.getElem?_replicate] at hf
  split at hf <;> cases hf

/-! ### The record's field -/

/-- A witness of the input gives one of the output when the gate sweep keeps `Fixes`. -/
theorem _root_.Clap.Opt.UnionFind.complete [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p}
    {rows : Opt.Rows p} {w : ℕ → ZMod p}
    (hg : ∀ θ : Opt.UnionFind.Subst p, Opt.UnionFind.Fixes w θ.forms →
      Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1.forms)
    (hs : rows.Sat w) :
    (Opt.UnionFind.run circuit σ rows).1.Sat (w ∘ (Opt.UnionFind.run circuit σ rows).2.wire) := by
  obtain ⟨h0, hrows⟩ := hs
  have hθ := Opt.UnionFind.fixes_build h0 hrows hg
  refine ⟨h0, fun q' hq' ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := Opt.mem_mapLoop.mp hq'
  have hap : (fun i ↦ evalCoeffs w ((Opt.UnionFind.build circuit σ rows).apply i)) = w :=
    funext hθ.getD
  refine (Opt.UnionFind.holds_row_iff _ w q).mpr ?_
  rw [hap]
  exact hrows q hq

end Clap.SoundComplete
