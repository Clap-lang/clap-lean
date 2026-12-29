import Clap.SoundComplete.Stages.Lowering
import Clap.SoundComplete.Stages.Forms
import Clap.SoundComplete.Gates.Witness

/-! Rows under the substitution of `unionFind`, its invariant, and the facts that make it sound. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### The value of a substituted form -/

/-- The form `[(i, 1)]` of wire `i` alone is worth `w i`. -/
theorem evalCoeffs_wire [Fact p.Prime] (w : ℕ → ZMod p) (i : ℕ) : evalCoeffs w [(i, 1)] = w i := by
  simp only [evalCoeffs, one_mul, add_zero]

/-- `substCoeffs G a` is worth `a` with each wire `i` at the value of `G i`. -/
theorem _root_.Clap.Opt.UnionFind.termsValue_substCoeffs [Fact p.Prime] (f : ℕ → ZMod p)
    (G : ℕ → Coefficients p) (a : Coefficients p) :
    termsValue f (Opt.UnionFind.substCoeffs G a) = termsValue (fun i ↦ termsValue f (G i)) a := by
  unfold Opt.UnionFind.substCoeffs
  dsimp only
  rw [termsValue_canonical]
  refine termsValue_flatMap f _ _ (fun i c ↦ ?_) a
  exact termsValue_map_mul f c _ (fun _ _ ↦ rfl) (G i)

/-- `θ.coeffs a` is worth `a` with each wire `i` at the value of `θ.apply i`. -/
theorem _root_.Clap.Opt.UnionFind.evalCoeffs_coeffs [Fact p.Prime] (θ : Opt.UnionFind.Subst p)
    (w : ℕ → ZMod p) (a : Coefficients p) :
    evalCoeffs w (θ.coeffs a) = evalCoeffs (fun i ↦ evalCoeffs w (θ.apply i)) a := by
  have hap : (fun i ↦ evalCoeffs w (θ.apply i)) = fun i ↦ termsValue w (θ.apply i) :=
    funext fun i ↦ evalCoeffs_eq_termsValue w _
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, hap]
  unfold Opt.UnionFind.Subst.coeffs
  split
  · exact Opt.UnionFind.termsValue_substCoeffs w _ a
  · rename_i h
    rw [termsValue_canonical]
    refine termsValue_congr fun t ht ↦ ?_
    have hn : θ.form? t.1 = none := by
      rw [← Option.not_isSome_iff_eq_none]
      intro hs
      exact h (List.any_eq_true.mpr ⟨t, ht, hs⟩)
    rw [Opt.UnionFind.Subst.apply, hn, Option.getD_none, termsValue_cons, one_mul]
    exact (add_zero (w t.1)).symm

/-- `θ.row q` holds exactly when `q` holds with each wire `i` at the value of `θ.apply i`. -/
theorem _root_.Clap.Opt.UnionFind.holds_row_iff [Fact p.Prime] (θ : Opt.UnionFind.Subst p)
    (w : ℕ → ZMod p) (q : NormalQuadratic p) :
    (θ.row q).Holds w ↔ q.Holds fun i ↦ evalCoeffs w (θ.apply i) := by
  unfold NormalQuadratic.Holds Opt.UnionFind.Subst.row
  rw [Opt.UnionFind.evalCoeffs_coeffs, Opt.UnionFind.evalCoeffs_coeffs,
    Opt.UnionFind.evalCoeffs_coeffs]

/-! ### The wires of a form -/

/-- When `G` of each wire of `a` is over wires below `N`, so is `substCoeffs G a`. -/
theorem _root_.Clap.Opt.UnionFind.lt_of_mem_substCoeffs [Fact p.Prime] {N : ℕ}
    {G : ℕ → Coefficients p} {a : Coefficients p} (h : ∀ s ∈ a, ∀ u ∈ G s.1, u.1 < N)
    {t : ℕ × ZMod p} (ht : t ∈ Opt.UnionFind.substCoeffs G a) : t.1 < N := by
  unfold Opt.UnionFind.substCoeffs at ht
  dsimp only at ht
  obtain ⟨s, hs, e⟩ := fst_mem_of_mem_canonical ht
  rw [← e]
  obtain ⟨⟨i, c⟩, hu, hsu⟩ := List.mem_flatMap.mp hs
  obtain ⟨⟨j, d⟩, hv, rfl⟩ := List.mem_map.mp hsu
  exact h _ hu (j, d) hv

/-! ### Steps that keep a property of the forms -/

/-- Writing at `v` a form with `Q` at `v` keeps `Q` of each form at its wire. -/
theorem forall_join_set! {Q : ℕ → Coefficients p → Prop} {forms : Array (Option (Coefficients p))}
    (h : ∀ i f, forms[i]?.join = some f → Q i f) {v : ℕ} {f : Coefficients p} (hf : Q v f) :
    ∀ i g, (forms.set! v (some f))[i]?.join = some g → Q i g := by
  intro i g hg
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hg
  split at hg
  · rename_i hvi
    subst hvi
    split at hg
    · obtain rfl := Option.some.inj hg
      exact hf
    · cases hg
  · exact h i g hg

/-- `solve` keeps `θ` or solves `d` for a wire of `d` past the inputs. -/
theorem _root_.Clap.Opt.UnionFind.Subst.solve_cases [Fact p.Prime] (θ : Opt.UnionFind.Subst p)
    (k cap : ℕ) (occs mulOccs : Array ℕ) (d : Coefficients p) :
    (θ.solve k cap occs mulOccs d).1 = θ ∨ ∃ v c, (v, c) ∈ d ∧ k < v ∧ (θ.solve k cap occs mulOccs d).1 =
      ⟨θ.forms.set! v (some (Opt.scaled (-Opt.inv c) (d.filter (·.1 != v))))⟩ := by
  unfold Opt.UnionFind.Subst.solve
  split
  · exact .inl rfl
  · rename_i v c hpiv
    unfold Opt.UnionFind.Subst.pivot? at hpiv
    by_cases hlen : d.length > (if cap == 1 then 2 else Opt.UnionFind.maxTerms + 1)
    · rw [if_pos hlen] at hpiv
      cases hpiv
    · rw [if_neg hlen] at hpiv
      dsimp only at hpiv
      split at hpiv
      · cases hpiv
      · rename_i v' c' hvc
        by_cases hok : (cap == 1 ||
            decide ((occs[v']?.getD 0 - 1) * (d.length - 2) ≤ d.length + cap)) = true
        · rw [if_pos hok] at hpiv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpiv.symm)
          obtain ⟨hmem, hk⟩ := List.foldlRecOn
            (motive := fun best : Option (ℕ × ZMod p) ↦ ∀ x, best = some x → x ∈ d ∧ k < x.1) d _
            (fun x hx ↦ by cases hx) (fun best hb t ht ↦ by
              rcases t with ⟨i, c⟩
              dsimp only
              intro x hx
              split at hx
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                split at hx
                · split_ifs at hx
                  all_goals first
                    | (obtain rfl := Option.some.inj hx; exact ⟨ht, hcond.1⟩)
                    | exact hb x hx
                · obtain rfl := Option.some.inj hx
                  exact ⟨ht, hcond.1⟩
              · exact hb x hx) (v, c) hvc
          exact .inr ⟨v, c, hmem, hk, rfl⟩
        · rw [if_neg hok] at hpiv
          cases hpiv

section

variable [Fact p.Prime] {P : Array (Option (Coefficients p)) → Prop}

/-- `find.go` keeps a property of the forms that rewriting a form keeps. -/
theorem _root_.Clap.Opt.UnionFind.Subst.find_go_inv (one : ZMod p)
    (hstep : ∀ forms v f, P forms → forms[v]?.join = some f →
      P (forms.set! v (some (Opt.UnionFind.substCoeffs (fun j ↦ (forms[j]?.join).getD [(j, one)])
        f)))) :
    ∀ (fuel : ℕ) (forms : Array (Option (Coefficients p))) (stack : List (ℕ × Bool)),
      P forms → P (Opt.UnionFind.Subst.find.go one forms stack fuel)
  | 0, forms, _, h => by
    rw [Opt.UnionFind.Subst.find.go.eq_1]
    exact h
  | fuel + 1, forms, [], h => by
    rw [Opt.UnionFind.Subst.find.go.eq_2]
    exact h
  | fuel + 1, forms, (v, ready) :: rest, h => by
    rw [Opt.UnionFind.Subst.find.go.eq_3]
    split
    · exact Opt.UnionFind.Subst.find_go_inv one hstep fuel _ _ h
    · rename_i f hf
      split
      · exact Opt.UnionFind.Subst.find_go_inv one hstep fuel _ _ (hstep forms v f h hf)
      · dsimp only
        split <;> exact Opt.UnionFind.Subst.find_go_inv one hstep fuel _ _ h

/-- `find` keeps a property of the forms that `find.go` keeps. -/
theorem _root_.Clap.Opt.UnionFind.Subst.find_inv
    (hgo : ∀ fuel forms stack, P forms → P (Opt.UnionFind.Subst.find.go 1 forms stack fuel))
    {θ : Opt.UnionFind.Subst p} (h : P θ.forms) (i : ℕ) : P (θ.find i).forms := by
  unfold Opt.UnionFind.Subst.find
  split
  · split
    · exact hgo _ _ _ h
    · exact h
  · exact h

/-- `walkNode` keeps a property of the forms that `find` keeps. -/
theorem _root_.Clap.Opt.UnionFind.walkNode_inv
    (hfind : ∀ (θ : Opt.UnionFind.Subst p) i, P θ.forms → P (θ.find i).forms)
    {acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p} (h : P acc.2.forms) (σ : HashConsSt p)
    (one : ZMod p) (r : ℕ) : P (Opt.UnionFind.walkNode σ one acc r).2.forms := by
  obtain ⟨⟨forms, polys, ids, index⟩, θ⟩ := acc
  unfold Opt.UnionFind.walkNode
  dsimp only at h ⊢
  split
  · exact h
  · exact hfind _ _ h
  · exact h
  · exact h

/-- `addAll` keeps a property of the forms that `union` keeps on each equality. -/
theorem _root_.Clap.Opt.UnionFind.addAll_inv {k : ℕ} {acc : Opt.UnionFind.Subst p × Bool}
    (h : P acc.1.forms) {eqs : Array (Coefficients p)}
    (hu : ∀ (θ : Opt.UnionFind.Subst p) e, e ∈ eqs → P θ.forms → P (θ.union k 1 #[] #[] e).1.forms) :
    P (Opt.UnionFind.addAll k acc eqs).1.forms := by
  unfold Opt.UnionFind.addAll
  refine foldIdx_inv (fun acc' : Opt.UnionFind.Subst p × Bool ↦ P acc'.1.forms) h
    fun i hi acc' ha ↦ ?_
  obtain ⟨θ, changed⟩ := acc'
  dsimp only at ha ⊢
  have hu' := hu θ eqs[i] (Array.getElem_mem hi) ha
  rcases hr : θ.union k 1 #[] #[] eqs[i] with ⟨θ', r⟩
  rw [hr] at hu'
  exact hu'

/-- `sweep` keeps a property of the forms that `visit` keeps on each row. -/
theorem _root_.Clap.Opt.UnionFind.sweep_inv {rows : Opt.Rows p} {cap : ℕ}
    (hv : ∀ (occs mulOccs : Array ℕ) (θ : Opt.UnionFind.Subst p) q, q ∈ rows.rows → P θ.forms →
      P (Opt.UnionFind.visit rows.numInputs cap occs mulOccs θ q).1.forms)
    (occs mulOccs : Array ℕ) {θ : Opt.UnionFind.Subst p} (h : P θ.forms)
    (seen : Array (Option (List ℕ))) :
    P (Opt.UnionFind.sweep rows cap occs mulOccs θ seen).1.forms := by
  unfold Opt.UnionFind.sweep
  refine foldIdx_inv
    (fun acc : Opt.UnionFind.Subst p × Array ℕ × Array ℕ × Array (Option (List ℕ)) × Bool ↦
      P acc.1.forms)
    h fun i hi acc ha ↦ ?_
  obtain ⟨θ, occs, mulOccs, seen, changed⟩ := acc
  dsimp only at ha ⊢
  repeat' split
  all_goals first
    | exact ha
    | exact hv _ _ _ _ (Array.getElem_mem hi) ha

/-- `quadSweep` keeps a property of the forms when `quadVisit` keeps it and an invariant on `seen`. -/
theorem _root_.Clap.Opt.UnionFind.quadSweep_inv {rows : Opt.Rows p} {cap : ℕ}
    (S : Opt.QuadKey p → Coefficients p → Prop)
    (hv : ∀ (occs mulOccs : Array ℕ) (θ : Opt.UnionFind.Subst p)
      (seen : Std.HashMap (Opt.QuadKey p) (Coefficients p)) q,
      q ∈ rows.rows → P θ.forms → (∀ qk L₀, seen[qk]? = some L₀ → S qk L₀) →
        let r := Opt.UnionFind.quadVisit rows.numInputs cap occs mulOccs θ seen q
        P r.1.forms ∧ ∀ qk L₀, r.2.2.2.1[qk]? = some L₀ → S qk L₀)
    (occs mulOccs : Array ℕ) {θ : Opt.UnionFind.Subst p} (h : P θ.forms) :
    P (Opt.UnionFind.quadSweep rows cap occs mulOccs θ).1.forms := by
  unfold Opt.UnionFind.quadSweep
  dsimp only
  exact (foldIdx_inv
    (fun acc : Opt.UnionFind.Subst p × Array ℕ × Array ℕ ×
        Std.HashMap (Opt.QuadKey p) (Coefficients p) × Bool ↦
      P acc.1.forms ∧ ∀ qk L₀, acc.2.2.2.1[qk]? = some L₀ → S qk L₀)
    ⟨h, fun qk L₀ h' ↦ by rw [Std.HashMap.getElem?_emptyWithCapacity] at h'; cases h'⟩
    fun i hi acc ha ↦ by
      obtain ⟨θ, occs, mulOccs, seen, changed⟩ := acc
      dsimp only at ha ⊢
      exact hv occs mulOccs θ seen rows.rows[i] (Array.getElem_mem hi) ha.1 ha.2).1

/-- `build.go` keeps a property of the forms that `gateSweep`, `sweep`, `quadSweep` and `flatten` keep. -/
theorem _root_.Clap.Opt.UnionFind.build_go_inv {circuit : Circuit} {σ : HashConsSt p}
    {rows : Opt.Rows p} (hg : ∀ θ : Opt.UnionFind.Subst p, P θ.forms →
      P (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1.forms)
    (hs : ∀ cap occs mulOccs (θ : Opt.UnionFind.Subst p) seen, P θ.forms →
      P (Opt.UnionFind.sweep rows cap occs mulOccs θ seen).1.forms)
    (hq : ∀ cap occs mulOccs (θ : Opt.UnionFind.Subst p), P θ.forms →
      P (Opt.UnionFind.quadSweep rows cap occs mulOccs θ).1.forms)
    (hf : ∀ θ : Opt.UnionFind.Subst p, P θ.forms → P θ.flatten.forms) :
    ∀ (n : ℕ) (occs mulOccs : Array ℕ) (θ : Opt.UnionFind.Subst p)
      (eqs elims : Array (Option (List ℕ))),
      P θ.forms → P (Opt.UnionFind.build.go circuit σ rows n occs mulOccs θ eqs elims).forms
  | 0, _, _, θ, _, _, h => by
    rw [Opt.UnionFind.build.go.eq_1]
    exact hf θ h
  | n + 1, occs, mulOccs, θ, eqs, elims, h => by
    rw [Opt.UnionFind.build.go.eq_2]
    set s₁ := Opt.UnionFind.sweep rows 1 occs mulOccs
      (Opt.UnionFind.gateSweep circuit σ rows.numInputs θ).1 eqs
    set s₂ := Opt.UnionFind.sweep rows Opt.UnionFind.fillCap s₁.2.1 s₁.2.2.1 s₁.1 elims
    have h1 : P s₂.1.forms :=
      hs Opt.UnionFind.fillCap s₁.2.1 s₁.2.2.1 s₁.1 elims (hs 1 occs mulOccs _ eqs (hg θ h))
    have h' := hq Opt.UnionFind.fillCap s₂.2.1 s₂.2.2.1 s₂.1 h1
    dsimp only
    split
    · exact Opt.UnionFind.build_go_inv hg hs hq hf n _ _ _ _ _ h'
    · exact hf _ h'

end

/-! ### The substitution's invariant -/

/-- The invariant of a substitution's forms that every step of `build` keeps. -/
structure _root_.Clap.Opt.UnionFind.Inv (k N : ℕ) (forms : Array (Option (Coefficients p))) :
    Prop where
  /-- ONE and the inputs, the wires up to `k`, have no form. -/
  inputs : ∀ i : ℕ, i ≤ k → forms[i]?.join = none
  /-- Every form is over wires below `N`. -/
  lt : ∀ (i : ℕ) (f : Coefficients p), forms[i]?.join = some f → ∀ t ∈ f, t.1 < N

/-- Writing a form over wires below `N` at a wire past the inputs keeps the invariant. -/
theorem _root_.Clap.Opt.UnionFind.Inv.set {k N : ℕ} {forms : Array (Option (Coefficients p))}
    (h : Opt.UnionFind.Inv k N forms) {v : ℕ} (hv : k < v) {f : Coefficients p}
    (hf : ∀ t ∈ f, t.1 < N) : Opt.UnionFind.Inv k N (forms.set! v (some f)) :=
  ⟨fun i hi ↦ by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (by omega), h.inputs i hi],
    forall_join_set! h.lt hf⟩

/-- Under `Inv`, the form of wire `j`, or `j` itself when it has none, has wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.lt_of_mem_getD {k N j : ℕ} {one : ZMod p}
    {forms : Array (Option (Coefficients p))} (h : Opt.UnionFind.Inv k N forms) (hj : j < N) :
    ∀ u ∈ (forms[j]?.join).getD [(j, one)], u.1 < N := by
  cases hf : forms[j]?.join with
  | none => simpa using hj
  | some f => exact h.lt j f hf

/-- Under the invariant, `θ.coeffs a` is over wires below `N` when `a` is. -/
theorem _root_.Clap.Opt.UnionFind.lt_of_mem_coeffs [Fact p.Prime] {k N : ℕ}
    {θ : Opt.UnionFind.Subst p} (hθ : Opt.UnionFind.Inv k N θ.forms) {a : Coefficients p}
    (ha : ∀ t ∈ a, t.1 < N) {t : ℕ × ZMod p} (ht : t ∈ θ.coeffs a) : t.1 < N := by
  unfold Opt.UnionFind.Subst.coeffs at ht
  split at ht
  · exact Opt.UnionFind.lt_of_mem_substCoeffs
      (fun s hs u hu ↦ hθ.lt_of_mem_getD (ha s hs) u hu) ht
  · obtain ⟨s, hs, e⟩ := fst_mem_of_mem_canonical ht
    exact e ▸ ha s hs

/-- `find.go` keeps the invariant, for any `one`, stack and fuel. -/
theorem _root_.Clap.Opt.UnionFind.Inv.find_go [Fact p.Prime] {k N : ℕ} (one : ZMod p) :
    ∀ (fuel : ℕ) (forms : Array (Option (Coefficients p))) (stack : List (ℕ × Bool)),
      Opt.UnionFind.Inv k N forms →
        Opt.UnionFind.Inv k N (Opt.UnionFind.Subst.find.go one forms stack fuel) :=
  Opt.UnionFind.Subst.find_go_inv one fun forms v f h hf ↦ by
    refine h.set ?_ fun t ht ↦ ?_
    · by_contra hle
      rw [h.inputs v (by omega)] at hf
      cases hf
    · exact Opt.UnionFind.lt_of_mem_substCoeffs
        (fun s hs u hu ↦ h.lt_of_mem_getD (h.lt v f hf s hs) u hu) ht

/-- `find` keeps the invariant. -/
theorem _root_.Clap.Opt.UnionFind.Inv.find [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (i : ℕ) : Opt.UnionFind.Inv k N (θ.find i).forms :=
  Opt.UnionFind.Subst.find_inv (Opt.UnionFind.Inv.find_go 1) h i

/-- `resolveCoeffs` keeps the invariant, and its form is over wires below `N` when `a` is. -/
theorem _root_.Clap.Opt.UnionFind.Inv.resolveCoeffs [Fact p.Prime] {k N : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N θ.forms) (a : Coefficients p) :
    Opt.UnionFind.Inv k N (θ.resolveCoeffs a).2.forms ∧
      ((∀ t ∈ a, t.1 < N) → ∀ t ∈ (θ.resolveCoeffs a).1, t.1 < N) := by
  unfold Opt.UnionFind.Subst.resolveCoeffs
  dsimp only
  have hθ := List.foldlRecOn
    (motive := fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Inv k N θ'.forms) a _ h
    fun θ' h' t _ ↦ h'.find t.1
  exact ⟨hθ, fun ha t ht ↦ Opt.UnionFind.lt_of_mem_coeffs hθ ha ht⟩

/-- `solve` keeps the invariant when `d` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.solve [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ) (uses mulUses : Array ℕ) {d : Coefficients p}
    (hd : ∀ t ∈ d, t.1 < N) : Opt.UnionFind.Inv k N (θ.solve k cap uses mulUses d).1.forms := by
  rcases θ.solve_cases k cap uses mulUses d with he | ⟨v, c, -, hk, he⟩ <;> rw [he]
  · exact h
  · exact h.set hk (lt_of_mem_scaled fun t ht ↦ hd t (List.mem_filter.mp ht).1)

/-- `union` keeps the invariant when `d` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.union [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ) (uses mulUses : Array ℕ) {d : Coefficients p}
    (hd : ∀ t ∈ d, t.1 < N) : Opt.UnionFind.Inv k N (θ.union k cap uses mulUses d).1.forms := by
  unfold Opt.UnionFind.Subst.union
  obtain ⟨h1, h2⟩ := h.resolveCoeffs d
  rcases hr : θ.resolveCoeffs d with ⟨d', θ'⟩
  rw [hr] at h1 h2
  exact h1.solve cap uses mulUses (h2 hd)

/-- `addAll` keeps the invariant when every equality is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.addAll [Fact p.Prime] {k N : ℕ}
    {acc : Opt.UnionFind.Subst p × Bool} (h : Opt.UnionFind.Inv k N acc.1.forms)
    {eqs : Array (Coefficients p)} (he : ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.addAll k acc eqs).1.forms :=
  Opt.UnionFind.addAll_inv h fun _ e he' h' ↦ h'.union 1 #[] #[] (he e he')

/-! ### The gate sweep -/

/-- `walkNode` keeps the invariant of its substitution. -/
theorem _root_.Clap.Opt.UnionFind.Inv.walkNode [Fact p.Prime] {k N : ℕ}
    {acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N acc.2.forms)
    (σ : HashConsSt p) (one : ZMod p) (r : ℕ) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.walkNode σ one acc r).2.forms :=
  Opt.UnionFind.walkNode_inv (fun _ i h' ↦ h'.find i) h σ one r

/-- Gates with the same shape have the same number of slots. -/
theorem _root_.Clap.Opt.UnionFind.gateSlots_of_shape {g g' : Gate}
    (h : Opt.UnionFind.shape g = Opt.UnionFind.shape g') : gateSlots g = gateSlots g' := by
  cases g <;> cases g' <;> first
    | rfl
    | (cases h <;> rfl)

/-- Every block of slots that `reps` records lies below `start`. -/
def _root_.Clap.Opt.UnionFind.RepeatsBelow (reps : Opt.UnionFind.Repeats) (start : ℕ) : Prop :=
  ∀ (g : Gate) (ids : List ℕ) (first : ℕ), reps[(Opt.UnionFind.shape g, ids)]? = some first →
    first + gateSlots g ≤ start

/-- Every num2bits block that `widths` records lies below `start`. -/
def _root_.Clap.Opt.UnionFind.WidthsBelow (widths : Opt.UnionFind.Widths) (start : ℕ) : Prop :=
  ∀ (ids : List ℕ) (before : Array (ℕ × ℕ)), widths[ids]? = some before →
    ∀ x ∈ before, x.2 + x.1 ≤ start

/-- `repeated` keeps `RepeatsBelow`, and its equalities are below `N` when the gate's slots are. -/
theorem _root_.Clap.Opt.UnionFind.repeated_spec [Fact p.Prime] {N start : ℕ}
    {reps : Opt.UnionFind.Repeats} (hr : Opt.UnionFind.RepeatsBelow reps start) (g : Gate)
    (ids : List ℕ) (hN : start + gateSlots g ≤ N) :
    (∀ e ∈ (Opt.UnionFind.repeated (p := p) reps g ids start).1, ∀ t ∈ e, t.1 < N) ∧
      Opt.UnionFind.RepeatsBelow (Opt.UnionFind.repeated (p := p) reps g ids start).2
        (start + gateSlots g) := by
  have hins : Opt.UnionFind.RepeatsBelow (reps.insertIfNew (Opt.UnionFind.shape g, ids) start)
      (start + gateSlots g) := by
    intro g' ids' first' h'
    rw [Std.HashMap.getElem?_insertIfNew] at h'
    split at h'
    · rename_i hc
      obtain rfl := Option.some.inj h'
      have := Opt.UnionFind.gateSlots_of_shape (congrArg Prod.fst (beq_iff_eq.mp hc.1))
      omega
    · have := hr g' ids' first' h'
      omega
  unfold Opt.UnionFind.repeated
  split
  · rename_i first reps' heq
    have hf : reps[(Opt.UnionFind.shape g, ids)]? = some first := by
      rw [← Std.HashMap.getThenInsertIfNew?_fst, heq]
    have hfirst := hr g ids first hf
    have hreps : reps' = reps.insertIfNew (Opt.UnionFind.shape g, ids) start := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    refine ⟨foldRange_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
      (fun e he ↦ absurd he (Array.not_mem_empty e)) (fun i eqs hi heqs e he t ht ↦ ?_),
      hreps ▸ hins⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact heqs e he t ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> dsimp only <;> omega
  · rename_i reps' heq
    have hreps : reps' = reps.insertIfNew (Opt.UnionFind.shape g, ids) start := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    exact ⟨fun e he ↦ absurd he (Array.not_mem_empty e), hreps ▸ hins⟩

/-- When the forms of the operands of `g` are constants, `evalGate` gives its witness on them. -/
theorem _root_.Clap.Opt.UnionFind.evalGate_constants [Fact p.Prime] {g : Gate}
    {F : ExprRef → Option (Coefficients p)}
    {f : ExprRef × Option (Coefficients p) → Option (ExprRef × ZMod p)}
    {vs : List (ExprRef × ZMod p)} (hvs : (g.args.zip (g.args.map F)).mapM f = some vs)
    (hf : ∀ r a, f (r, a) = (a.bind Opt.constantOf?).map (r, ·)) :
    Opt.UnionFind.evalGate g vs = gateWitness g (fun e ↦ ((F e).bind Opt.constantOf?).getD 0) ∧
      ∀ e ∈ g.args, ((F e).bind Opt.constantOf?).isSome := by
  rw [← List.map_prod_left_eq_zip, List.mapM_map] at hvs
  obtain ⟨h1, h2⟩ := mapM_eq_some_mem _ _ vs hvs
  simp only [Function.comp_apply, hf] at h1 h2
  refine ⟨evalGate_eq_gateWitness (fun y hy ↦ ?_) (fun e he ↦ ?_), fun e he ↦ ?_⟩
  · obtain ⟨x, -, hxy⟩ := h1 y hy
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hxy
    simp only [hc, Option.getD_some]
  · obtain ⟨y, hy, hxy⟩ := h2 e he
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hxy
    exact ⟨c, hy⟩
  · obtain ⟨y, -, hxy⟩ := h2 e he
    obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp hxy
    exact Option.isSome_iff_exists.mpr ⟨c, hc⟩

/-- The equalities of `constants` are below `N` when the gate's slots are. -/
theorem _root_.Clap.Opt.UnionFind.lt_of_mem_constants [Fact p.Prime] {N start : ℕ} (g : Gate)
    (F : ExprRef → Option (Coefficients p)) (hN : start + gateSlots g ≤ N) (h0 : 0 < N) :
    ∀ e ∈ Opt.UnionFind.constants g g.args (g.args.map F) start, ∀ t ∈ e, t.1 < N := by
  unfold Opt.UnionFind.constants
  dsimp only
  split
  · rename_i outputs heq
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp heq
    have hsize : (Opt.UnionFind.evalGate g vs).size = gateSlots g := by
      rw [(Opt.UnionFind.evalGate_constants hvs fun _ _ ↦ rfl).1, size_gateWitness]
    refine foldIdx_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
      (fun e he ↦ absurd he (Array.not_mem_empty e)) fun i hi eqs heqs e he t ht ↦ ?_
    rcases Array.mem_push.mp he with he | rfl
    · exact heqs e he t ht
    · rcases mem_insertCoeff ht with ht | ⟨h', -⟩
      · rw [List.mem_singleton] at ht
        subst ht
        dsimp only
        omega
      · rw [h']
        exact h0
  · exact fun e he ↦ absurd he (Array.not_mem_empty e)

/-- `overlap` keeps `WidthsBelow`, and its equalities are below `N` when the `w` slots are. -/
theorem _root_.Clap.Opt.UnionFind.overlap_spec [Fact p.Prime] {N start w : ℕ}
    {widths : Opt.UnionFind.Widths} (hw : Opt.UnionFind.WidthsBelow widths start) (ids : List ℕ)
    (hN : start + w ≤ N) :
    (∀ e ∈ (Opt.UnionFind.overlap (p := p) widths w ids start).1, ∀ t ∈ e, t.1 < N) ∧
      Opt.UnionFind.WidthsBelow (Opt.UnionFind.overlap (p := p) widths w ids start).2
        (start + w) := by
  have hins : Opt.UnionFind.WidthsBelow (widths.insertIfNew ids #[(w, start)]) (start + w) := by
    intro ids' before h' x hx
    rw [Std.HashMap.getElem?_insertIfNew] at h'
    split at h'
    · obtain rfl := Option.some.inj h'
      rw [List.mem_toArray, List.mem_singleton] at hx
      subst hx
      dsimp only
      omega
    · have := hw ids' before h' x hx
      omega
  unfold Opt.UnionFind.overlap
  split
  · rename_i widths' heq
    have hw' : widths' = widths.insertIfNew ids #[(w, start)] := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    exact ⟨fun e he ↦ absurd he (Array.not_mem_empty e), hw' ▸ hins⟩
  · rename_i before widths' heq
    have hb : widths[ids]? = some before := by
      rw [← Std.HashMap.getThenInsertIfNew?_fst, heq]
    have hbefore := hw ids before hb
    have hw' : widths' = widths.insertIfNew ids #[(w, start)] := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    refine ⟨?_, ?_⟩
    · dsimp only
      refine foldIdx_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
        (fun e he ↦ absurd he (Array.not_mem_empty e)) fun i hi eqs heqs ↦ ?_
      have hx := hbefore before[i] (Array.getElem_mem hi)
      split
      · exact heqs
      · refine foldRange_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
          (foldRange_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
            (foldRange_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N) heqs
              ?_) ?_) ?_
        · intro j eqs' hj h' e he t ht
          rcases Array.mem_push.mp he with he | rfl
          · exact h' e he t ht
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            have := Nat.min_le_left before[i].1 w
            have := Nat.min_le_right before[i].1 w
            rcases ht with rfl | rfl <;> dsimp only <;> omega
        · intro j eqs' hj h' e he t ht
          rcases Array.mem_push.mp he with he | rfl
          · exact h' e he t ht
          · rw [List.mem_singleton] at ht
            subst ht
            dsimp only
            omega
        · intro j eqs' hj h' e he t ht
          rcases Array.mem_push.mp he with he | rfl
          · exact h' e he t ht
          · rw [List.mem_singleton] at ht
            subst ht
            dsimp only
            omega
    · dsimp only
      split
      · exact hw' ▸ hins
      · intro ids' before' h' x hx
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · obtain rfl := Option.some.inj h'
          rcases Array.mem_push.mp hx with hx | rfl
          · have := hbefore x hx
            omega
          · dsimp only
            omega
        · exact (hw' ▸ hins) ids' before' h' x hx

/-- `gateSweep` keeps the invariant when the circuit with `k` inputs has `N` wires. -/
theorem _root_.Clap.Opt.UnionFind.Inv.gateSweep [Fact p.Prime] {k N : ℕ} {circuit : Circuit}
    (σ : HashConsSt p) {θ : Opt.UnionFind.Subst p} (hN : N = circuit.numVars k + 1)
    (h : Opt.UnionFind.Inv k N θ.forms) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.gateSweep circuit σ k θ).1.forms := by
  unfold Opt.UnionFind.gateSweep
  dsimp only
  refine foldIdx_of_inv
    (Q := fun acc : Opt.UnionFind.Subst p × Bool × Opt.UnionFind.Keys p × Opt.UnionFind.Repeats ×
      Opt.UnionFind.Widths × ℕ ↦ Opt.UnionFind.Inv k N acc.1.forms)
    (fun i acc ↦ Opt.UnionFind.Inv k N acc.1.forms ∧
      acc.2.2.2.2.2 = Circuit.numVars (circuit.take i) k + 1 ∧
      Opt.UnionFind.RepeatsBelow acc.2.2.2.1 acc.2.2.2.2.2 ∧
      Opt.UnionFind.WidthsBelow acc.2.2.2.2.1 acc.2.2.2.2.2)
    ⟨h, by simp only [Circuit.numVars, Array.extract_zero, List.map_toArray, List.map_nil,
      List.sum_toArray, List.sum_nil, add_zero],
      fun _ _ _ h' ↦ (by rw [Std.HashMap.getElem?_empty] at h'; cases h'),
      fun _ _ h' ↦ (by rw [Std.HashMap.getElem?_empty] at h'; cases h')⟩
    (fun i hi acc hP ↦ ?_) fun _ h' ↦ h'.1
  obtain ⟨θ, changed, keys, reps, widths, start⟩ := acc
  obtain ⟨hθ, hs, hr, hw⟩ := hP
  dsimp only at hθ hs hr hw ⊢
  have hle : start + gateSlots circuit[i] ≤ N := by
    have := numVars_take_le (circuit := circuit) (Nat.succ_le_of_lt hi) le_rfl k
    rw [take_size_eq, numVars_take_succ hi] at this
    omega
  refine ⟨Opt.UnionFind.Inv.addAll (foldRange_inv
    (fun acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p ↦ Opt.UnionFind.Inv k N acc.2.forms) hθ
    fun _ acc _ h' ↦ h'.walkNode σ 1 _) ?_, by rw [hs, numVars_take_succ hi]; omega, ?_, ?_⟩
  · intro e he t ht
    rcases Array.mem_append.mp he with he | he
    · rcases Array.mem_append.mp he with he | he
      · split at he
        · exact absurd he (Array.not_mem_empty e)
        · exact (Opt.UnionFind.repeated_spec hr _ _ hle).1 e he t ht
      · split at he
        · exact absurd he (Array.not_mem_empty e)
        · exact Opt.UnionFind.lt_of_mem_constants _ _ hle (by omega) e he t ht
    · split at he
      · rename_i w e' hg
        have hgs : gateSlots circuit[i] = w := by rw [hg]; rfl
        exact (Opt.UnionFind.overlap_spec hw _ (hgs ▸ hle)).1 e he t ht
      · exact absurd he (Array.not_mem_empty e)
  · split
    · intro g ids first h'
      have := hr g ids first h'
      omega
    · exact (Opt.UnionFind.repeated_spec hr _ _ hle).2
  · split
    · rename_i w e' hg
      have hgs : gateSlots circuit[i] = w := by rw [hg]; rfl
      rw [hgs]
      exact (Opt.UnionFind.overlap_spec hw _ (hgs ▸ hle)).2
    · intro ids before h' x hx
      have := hw ids before h' x hx
      omega

/-! ### The row sweeps and the rounds -/

/-- `visit` keeps the invariant when `q` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.visit [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ) (occs mulOccs : Array ℕ) {q : NormalQuadratic p}
    (hq : ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.visit k cap occs mulOccs θ q).1.forms := by
  have hA : ∀ t ∈ q.A, t.1 < N := fun t ht ↦
    hq t (List.mem_append_left _ (List.mem_append_left _ ht))
  have hB : ∀ t ∈ q.B, t.1 < N := fun t ht ↦
    hq t (List.mem_append_left _ (List.mem_append_right _ ht))
  have hC : ∀ t ∈ q.C, t.1 < N := fun t ht ↦ hq t (List.mem_append_right _ ht)
  obtain ⟨h1, h1'⟩ := h.resolveCoeffs q.A
  obtain ⟨h2, h2'⟩ := h1.resolveCoeffs q.B
  unfold Opt.UnionFind.visit
  dsimp only
  split
  · exact h2
  · rename_i L hL
    obtain ⟨h3, h3'⟩ := h2.resolveCoeffs L
    have hd := h3' (lt_of_mem_linearForm? (h1' hA) (h2' hB) hC hL)
    have hs := h3.solve cap occs mulOccs hd
    split
    · rename_i θ' heq
      rw [heq] at hs
      exact hs
    · rename_i θ' heq
      rw [heq] at hs
      exact hs

/-- `sweep` keeps the invariant when every row is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.sweep [Fact p.Prime] {N : ℕ} {rows : Opt.Rows p}
    (hrows : ∀ q ∈ rows.rows, ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) (cap : ℕ) (occs mulOccs : Array ℕ)
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv rows.numInputs N θ.forms)
    (seen : Array (Option (List ℕ))) :
    Opt.UnionFind.Inv rows.numInputs N (Opt.UnionFind.sweep rows cap occs mulOccs θ seen).1.forms :=
  Opt.UnionFind.sweep_inv (fun u mu _ q hq h' ↦ h'.visit cap u mu (hrows q hq)) occs mulOccs h seen

/-- `quadVisit` keeps the invariant and wire bounds on `seen` when `q` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.quadVisit [Fact p.Prime] {k N : ℕ} (h0 : 0 < N)
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ)
    (occs mulOccs : Array ℕ) {seen : Std.HashMap (Opt.QuadKey p) (Coefficients p)}
    (hseen : ∀ (qk : Opt.QuadKey p) (L₀ : Coefficients p), seen[qk]? = some L₀ → ∀ t ∈ L₀, t.1 < N)
    {q : NormalQuadratic p} (hq : ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) :
    let r := Opt.UnionFind.quadVisit k cap occs mulOccs θ seen q
    Opt.UnionFind.Inv k N r.1.forms ∧
      ∀ (qk : Opt.QuadKey p) (L₀ : Coefficients p), r.2.2.2.1[qk]? = some L₀ → ∀ t ∈ L₀, t.1 < N := by
  have hA : ∀ t ∈ q.A, t.1 < N := fun t ht ↦
    hq t (List.mem_append_left _ (List.mem_append_left _ ht))
  have hB : ∀ t ∈ q.B, t.1 < N := fun t ht ↦
    hq t (List.mem_append_left _ (List.mem_append_right _ ht))
  have hC : ∀ t ∈ q.C, t.1 < N := fun t ht ↦ hq t (List.mem_append_right _ ht)
  obtain ⟨h1, h1'⟩ := h.resolveCoeffs q.A
  obtain ⟨h2, h2'⟩ := h1.resolveCoeffs q.B
  unfold Opt.UnionFind.quadVisit
  dsimp only
  split
  · exact ⟨h2, hseen⟩
  · obtain ⟨h3, h3'⟩ := h2.resolveCoeffs q.C
    split
    · exact ⟨h3, hseen⟩
    · rename_i qk Lm hent
      have hLm : ∀ t ∈ Lm, t.1 < N :=
        lt_of_mem_quadEntry? h0 (h1' hA) (h2' hB) (h3' hC) hent
      split
      · refine ⟨h3, fun qk' L' h' ↦ ?_⟩
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · obtain rfl := Option.some.inj h'
          exact hLm
        · exact hseen qk' L' h'
      · rename_i L₀ hL₀
        have hL₀' : ∀ t ∈ L₀, t.1 < N := hseen qk L₀ hL₀
        obtain ⟨h4, h4'⟩ := h3.resolveCoeffs (Lm ++ Opt.negated L₀)
        split
        · exact ⟨h4, hseen⟩
        · have hd := h4' fun t ht ↦ by
            rcases List.mem_append.mp ht with ht | ht
            · exact hLm t ht
            · exact lt_of_mem_negated hL₀' t ht
          have hs := h4.solve cap occs mulOccs hd
          split
          · rename_i θ' heq
            rw [heq] at hs
            exact ⟨hs, hseen⟩
          · rename_i θ' heq
            rw [heq] at hs
            exact ⟨hs, hseen⟩

/-- `quadSweep` keeps the invariant when `0 < N` and every row is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.quadSweep [Fact p.Prime] {N : ℕ} (h0 : 0 < N)
    {rows : Opt.Rows p} (hrows : ∀ q ∈ rows.rows, ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N)
    (cap : ℕ) (occs mulOccs : Array ℕ) {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv rows.numInputs N θ.forms) :
    Opt.UnionFind.Inv rows.numInputs N (Opt.UnionFind.quadSweep rows cap occs mulOccs θ).1.forms :=
  Opt.UnionFind.quadSweep_inv (fun _ L₀ ↦ ∀ t ∈ L₀, t.1 < N)
    (fun u mu _ _ q hq h' hseen ↦ h'.quadVisit h0 cap u mu hseen (hrows q hq)) occs mulOccs h

/-- `flatten` keeps the invariant. -/
theorem _root_.Clap.Opt.UnionFind.Inv.flatten [Fact p.Prime] {k N : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N θ.forms) :
    Opt.UnionFind.Inv k N θ.flatten.forms :=
  foldRange_inv (fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Inv k N θ'.forms) h
    fun i _ _ h' ↦ h'.find i

/-- `build.go` keeps the invariant when the circuit has `N` wires and the rows are over them. -/
theorem _root_.Clap.Opt.UnionFind.Inv.build_go [Fact p.Prime] {N : ℕ} {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (hN : N = circuit.numVars rows.numInputs + 1)
    (hrows : ∀ q ∈ rows.rows, ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) :
    ∀ (n : ℕ) (occs mulOccs : Array ℕ) (θ : Opt.UnionFind.Subst p)
      (eqs elims : Array (Option (List ℕ))),
      Opt.UnionFind.Inv rows.numInputs N θ.forms →
        Opt.UnionFind.Inv rows.numInputs N
          (Opt.UnionFind.build.go circuit σ rows n occs mulOccs θ eqs elims).forms :=
  Opt.UnionFind.build_go_inv (fun _ h ↦ h.gateSweep σ hN)
    (fun cap u mu _ seen h ↦ h.sweep hrows cap u mu seen)
    (fun cap u mu _ h ↦ h.quadSweep (by omega) hrows cap u mu) (fun _ h ↦ h.flatten)

/-- On well formed rows over the circuit's layout `build` gives forms with the invariant. -/
theorem _root_.Clap.Opt.UnionFind.inv_build [Fact p.Prime] {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (hwf : rows.WF)
    (hw : rows.numWires = circuit.numVars rows.numInputs + 1) :
    Opt.UnionFind.Inv rows.numInputs rows.numWires (Opt.UnionFind.build circuit σ rows).forms := by
  unfold Opt.UnionFind.build
  refine Opt.UnionFind.Inv.build_go hw (fun q hq t ht ↦ hwf.lt_numWires hq ht) _ _ _ _ _ _
    ⟨fun i _ ↦ ?_, fun i f hf ↦ ?_⟩
  · rw [Array.getElem?_replicate]
    split <;> rfl
  · rw [Array.getElem?_replicate] at hf
    split at hf <;> cases hf

/-! ### The record's fields -/

/-- On well formed rows over the circuit's layout the forms of `build` keep ONE and the inputs. -/
theorem _root_.Clap.Opt.UnionFind.back_inputs [Fact p.Prime] {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (hwf : rows.WF)
    (hw : rows.numWires = circuit.numVars rows.numInputs + 1) :
    ∀ w, ∀ i ≤ rows.numInputs,
      evalCoeffs w ((Opt.UnionFind.build circuit σ rows).apply i) = w i := by
  intro w i hi
  have hn := (Opt.UnionFind.inv_build (σ := σ) hwf hw).inputs i hi
  show evalCoeffs w (((Opt.UnionFind.build circuit σ rows).forms[i]?.join).getD [(i, 1)]) = w i
  rw [hn, Option.getD_none, evalCoeffs_wire]

/-- On well formed rows over the circuit's layout a witness of the output gives one of the input. -/
theorem _root_.Clap.Opt.UnionFind.sound [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p}
    {rows : Opt.Rows p} (hwf : rows.WF) (hw : rows.numWires = circuit.numVars rows.numInputs + 1) :
    ∀ w, (Opt.UnionFind.run circuit σ rows).1.Sat w →
      rows.Sat fun i ↦ evalCoeffs w ((Opt.UnionFind.build circuit σ rows).apply i) := by
  intro w ⟨h0, hrows⟩
  refine ⟨?_, fun q hq ↦ ?_⟩
  · show evalCoeffs w ((Opt.UnionFind.build circuit σ rows).apply 0) = 1
    rw [Opt.UnionFind.back_inputs hwf hw w 0 (Nat.zero_le _), h0]
  · exact (Opt.UnionFind.holds_row_iff _ w q).mp (hrows _ (Opt.mem_mapLoop.mpr ⟨q, hq, rfl⟩))

/-- On well formed rows over the circuit's layout the output is well formed. -/
theorem _root_.Clap.Opt.UnionFind.wf [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p}
    {rows : Opt.Rows p} (hwf : rows.WF) (hw : rows.numWires = circuit.numVars rows.numInputs + 1) :
    (Opt.UnionFind.run circuit σ rows).1.WF := by
  have hθ := Opt.UnionFind.inv_build (σ := σ) hwf hw
  have hc : ∀ a : Coefficients p, (∀ t ∈ a, t.1 < rows.numWires) →
      CanonicalOver rows.numWires ((Opt.UnionFind.build circuit σ rows).coeffs a) := by
    intro a ha
    obtain ⟨L, hL⟩ : ∃ L, (Opt.UnionFind.build circuit σ rows).coeffs a = Opt.canonical L := by
      unfold Opt.UnionFind.Subst.coeffs
      split
      · exact ⟨_, rfl⟩
      · exact ⟨a, rfl⟩
    refine ⟨hL ▸ sortedCoeffs_canonical L, fun t ht ↦
      ⟨Opt.UnionFind.lt_of_mem_coeffs hθ ha ht, ne_zero_of_mem_canonical t (hL ▸ ht)⟩⟩
  refine ⟨hwf.1, fun q' hq' ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := Opt.mem_mapLoop.mp hq'
  obtain ⟨hA, hB, hC⟩ := hwf.2 q hq
  exact ⟨hc q.A fun t ht ↦ (hA.2 t ht).1, hc q.B fun t ht ↦ (hB.2 t ht).1,
    hc q.C fun t ht ↦ (hC.2 t ht).1⟩

end Clap.SoundComplete
