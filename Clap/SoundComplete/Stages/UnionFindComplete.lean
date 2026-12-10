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
    Opt.UnionFind.Fixes w (forms.set! v (some f)) := by
  have hne : ∀ i : ℕ, v ≠ i → (forms.set! v (some f))[i]? = forms[i]? := by
    intro i hvi
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg hvi]
  have hself : (forms.set! v (some f))[v]?.join = some f ∨
      (forms.set! v (some f))[v]? = forms[v]? := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_pos rfl]
    by_cases hs : v < forms.size
    · exact .inl (by rw [if_pos hs, Option.join_some])
    · exact .inr (by rw [if_neg hs, Array.getElem?_eq_none (by omega)])
  intro i g hg
  by_cases hvi : v = i
  · subst hvi
    rcases hself with he | he
    · rw [he] at hg
      obtain rfl := Option.some.inj hg
      exact hf
    · rw [he] at hg
      exact h v g hg
  · rw [hne i hvi] at hg
    exact h i g hg

/-- Under `Fixes`, the form of wire `j`, or `j` itself when it has none, is worth `w j`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.getD [Fact p.Prime] {w : ℕ → ZMod p}
    {forms : Array (Option (Coefficients p))} (h : Opt.UnionFind.Fixes w forms) (j : ℕ) :
    evalCoeffs w ((forms[j]?.join).getD [(j, 1)]) = w j := by
  cases hf : forms[j]?.join with
  | none =>
    rw [Option.getD_none]
    show 1 * w j + 0 = w j
    rw [one_mul, add_zero]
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
        Opt.UnionFind.Fixes w (Opt.UnionFind.Subst.find.go 1 forms stack fuel)
  | 0, forms, _, h => by
    rw [Opt.UnionFind.Subst.find.go.eq_1]
    exact h
  | fuel + 1, forms, [], h => by
    rw [Opt.UnionFind.Subst.find.go.eq_2]
    exact h
  | fuel + 1, forms, (v, ready) :: rest, h => by
    rw [Opt.UnionFind.Subst.find.go.eq_3]
    split
    · exact Opt.UnionFind.Fixes.find_go fuel _ _ h
    · rename_i f hf
      split
      · refine Opt.UnionFind.Fixes.find_go fuel _ _ (h.set ?_)
        rw [evalCoeffs_eq_termsValue, Opt.UnionFind.termsValue_substCoeffs,
          termsValue_congr (g := w) fun t _ ↦ ?_, ← evalCoeffs_eq_termsValue]
        · exact h v f hf
        · exact (evalCoeffs_eq_termsValue w _).symm.trans (h.getD t.1)
      · dsimp only
        split
        · exact Opt.UnionFind.Fixes.find_go fuel _ _ h
        · exact Opt.UnionFind.Fixes.find_go fuel _ _ h

/-- `find` keeps `Fixes`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.find [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (i : ℕ) :
    Opt.UnionFind.Fixes w (θ.find i).forms := by
  unfold Opt.UnionFind.Subst.find
  split
  · split
    · exact Opt.UnionFind.Fixes.find_go _ _ _ h
    · exact h
  · exact h

/-- `resolveCoeffs` keeps `Fixes`, and its form is canonical and worth `a`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.resolveCoeffs [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (a : Coefficients p) :
    Opt.UnionFind.Fixes w (θ.resolveCoeffs a).2.forms ∧
      evalCoeffs w (θ.resolveCoeffs a).1 = evalCoeffs w a ∧
      ∃ L, (θ.resolveCoeffs a).1 = Opt.canonical L := by
  unfold Opt.UnionFind.Subst.resolveCoeffs
  dsimp only
  have hθ := foldl_inv (fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Fixes w θ'.forms) _ a θ
    (fun θ' t _ h' ↦ h'.find t.1) h
  refine ⟨hθ, hθ.evalCoeffs_coeffs a, ?_⟩
  unfold Opt.UnionFind.Subst.coeffs
  split
  · exact ⟨_, rfl⟩
  · exact ⟨a, rfl⟩

/-! ### Solving an equality that holds -/

/-- Sorted terms with the term `(v, c)` are worth `c * f v` plus the other terms. -/
theorem termsValue_eq_mul_add_filter {f : ℕ → ZMod p} {v : ℕ} {c : ZMod p} :
    ∀ {a : Coefficients p}, a.Pairwise (fun s t ↦ s.1 < t.1) → (v, c) ∈ a →
      termsValue f a = c * f v + termsValue f (a.filter (·.1 != v))
  | [], _, h => absurd h List.not_mem_nil
  | (i, d) :: a, hs, h => by
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hkeep : a.filter (·.1 != v) = a := List.filter_eq_self.mpr fun t ht ↦ by
        have := hs.1 t ht
        simp only [bne_iff_ne, ne_eq]
        omega
      rw [List.filter_cons_of_neg (by simp only [bne_self_eq_false, Bool.false_eq_true,
        not_false_eq_true]), hkeep, termsValue_cons]
    · have hne : i ≠ v := by
        have := hs.1 (v, c) h
        omega
      rw [List.filter_cons_of_pos (by simpa only [bne_iff_ne, ne_eq] using hne), termsValue_cons,
        termsValue_cons, termsValue_eq_mul_add_filter hs.2 h]
      ring

/-- `inv c * c` is 1 when `c` is nonzero. -/
theorem inv_mul_self_of_ne_zero [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) : Opt.inv c * c = 1 := by
  unfold Opt.inv
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have h1 : c = 1 := ZMod.val_injective p (by rw [ZMod.val_one]; exact beq_iff_eq.mp h)
      rw [h1, one_mul]
    · have h1 : c + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val c, ← Nat.cast_one, ← Nat.cast_add, beq_iff_eq.mp h,
          ZMod.natCast_self]
      rw [eq_neg_of_add_eq_zero_left h1, neg_mul_neg, one_mul]
  · exact inv_mul_cancel₀ hc

/-- `solve` keeps `Fixes` when `d` is canonical and worth 0. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.solve [Fact p.Prime] {w : ℕ → ZMod p}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (k cap : ℕ) (uses : Array ℕ)
    {d : Coefficients p} (hd : ∃ L, d = Opt.canonical L) (h0 : evalCoeffs w d = 0) :
    Opt.UnionFind.Fixes w (θ.solve k cap uses d).1.forms := by
  unfold Opt.UnionFind.Subst.solve
  split
  · exact h
  · dsimp only
    split
    · exact h
    · rename_i v c hvc
      obtain ⟨hmem, -⟩ := foldl_inv
        (fun best : Option (ℕ × ZMod p) ↦ ∀ x, best = some x → x ∈ d ∧ k < x.1) _ d none
        (fun best t ht hb ↦ by
          rcases t with ⟨i, c⟩
          dsimp only
          intro x hx
          split at hx
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            split at hx
            · split at hx
              · obtain rfl := Option.some.inj hx
                exact ⟨ht, hcond.1⟩
              · exact hb x hx
            · obtain rfl := Option.some.inj hx
              exact ⟨ht, hcond.1⟩
          · exact hb x hx)
        (fun x hx ↦ by cases hx) (v, c) hvc
      refine h.set ?_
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
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (k cap : ℕ) (uses : Array ℕ)
    {d : Coefficients p} (h0 : evalCoeffs w d = 0) :
    Opt.UnionFind.Fixes w (θ.union k cap uses d).1.forms := by
  unfold Opt.UnionFind.Subst.union
  obtain ⟨h1, h2, h3⟩ := h.resolveCoeffs d
  rcases hr : θ.resolveCoeffs d with ⟨d', θ'⟩
  rw [hr] at h1 h2 h3
  exact h1.solve k cap uses h3 (h2.trans h0)

/-- `addAll` keeps `Fixes` when every equality is worth 0. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.addAll [Fact p.Prime] {w : ℕ → ZMod p} {k : ℕ}
    {acc : Opt.UnionFind.Subst p × Bool} (h : Opt.UnionFind.Fixes w acc.1.forms)
    {eqs : Array (Coefficients p)} (he : ∀ e ∈ eqs, evalCoeffs w e = 0) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.addAll k acc eqs).1.forms := by
  unfold Opt.UnionFind.addAll
  refine foldIdx_of_inv
    (Q := fun acc' : Opt.UnionFind.Subst p × Bool ↦ Opt.UnionFind.Fixes w acc'.1.forms)
    (fun _ acc' ↦ Opt.UnionFind.Fixes w acc'.1.forms) h (fun i hi acc' ha ↦ ?_) fun _ ha ↦ ha
  obtain ⟨θ, changed⟩ := acc'
  dsimp only at ha ⊢
  have hu := ha.union k 1 #[] (he _ (Array.getElem_mem hi))
  rcases hr : θ.union k 1 #[] eqs[i] with ⟨θ', r⟩
  rw [hr] at hu
  exact hu

/-! ### The row sweeps and the rounds -/

/-- `visit` keeps `Fixes` when ONE is 1 and `q` holds. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.visit [Fact p.Prime] {w : ℕ → ZMod p} {k : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w θ.forms) (h0 : w 0 = 1) (cap : ℕ)
    (uses : Array ℕ) {q : NormalQuadratic p} (hq : q.Holds w) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.visit k cap uses θ q).1.forms := by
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
    have hs := h3.solve k cap uses hc (hd.trans hL0)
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
    (hrows : ∀ q ∈ rows.rows, q.Holds w) (cap : ℕ) (uses : Array ℕ)
    (seen : Array (Option (List ℕ))) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.sweep rows cap uses θ seen).1.forms := by
  unfold Opt.UnionFind.sweep
  refine foldIdx_of_inv (Q := fun acc : Opt.UnionFind.Subst p × Array (Option (List ℕ)) × Bool ↦
      Opt.UnionFind.Fixes w acc.1.forms)
    (fun _ acc ↦ Opt.UnionFind.Fixes w acc.1.forms) h (fun i hi acc ha ↦ ?_) fun _ h ↦ h
  obtain ⟨θ, seen, changed⟩ := acc
  dsimp only at ha ⊢
  repeat' split
  all_goals first
    | exact ha
    | exact ha.visit h0 cap uses (hrows _ (Array.getElem_mem hi))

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
      Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1.forms)
    (uses : Array ℕ) :
    ∀ (n : ℕ) (θ : Opt.UnionFind.Subst p) (eqs elims : Array (Option (List ℕ))),
      Opt.UnionFind.Fixes w θ.forms →
        Opt.UnionFind.Fixes w (Opt.UnionFind.build.go circuit σ rows uses n θ eqs elims).forms
  | 0, θ, _, _, h => by
    rw [Opt.UnionFind.build.go.eq_1]
    exact h.flatten
  | n + 1, θ, eqs, elims, h => by
    rw [Opt.UnionFind.build.go.eq_2]
    have h' := ((hg θ h).sweep h0 hrows 1 #[] eqs).sweep h0 hrows Opt.UnionFind.cap uses elims
    dsimp only
    split
    · exact Opt.UnionFind.Fixes.build_go h0 hrows hg uses n _ _ _ h'
    · exact h'.flatten

/-- `build` gives forms with `Fixes` when ONE is 1, every row holds and the gate sweep keeps it. -/
theorem _root_.Clap.Opt.UnionFind.fixes_build [Fact p.Prime] {w : ℕ → ZMod p} {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (h0 : w 0 = 1) (hrows : ∀ q ∈ rows.rows, q.Holds w)
    (hg : ∀ θ : Opt.UnionFind.Subst p, Opt.UnionFind.Fixes w θ.forms →
      Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1.forms) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.build circuit σ rows).forms := by
  unfold Opt.UnionFind.build
  refine Opt.UnionFind.Fixes.build_go h0 hrows hg _ _ _ _ _ fun i f hf ↦ ?_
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
