import Clap.SoundComplete.Stages.FreeRows
import Clap.SoundComplete.Gates.Witness

/-! Rows under the substitution of `unionFind`, its invariant, and the facts that make it sound. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### The value of a substituted form -/

/-- When `g (i, c)` is worth `c * G i` for each term, `a.flatMap g` is worth `a` under `G`. -/
theorem termsValue_flatMap (f : ℕ → ZMod p) (g : ℕ × ZMod p → Coefficients p) (G : ℕ → ZMod p)
    (hg : ∀ i c, termsValue f (g (i, c)) = c * G i) :
    ∀ a : Coefficients p, termsValue f (a.flatMap g) = termsValue G a
  | [] => rfl
  | (i, c) :: a => by
    rw [List.flatMap_cons, termsValue_append, termsValue_cons, hg, termsValue_flatMap f g G hg a]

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

/-- Each wire of `canonical a` is a wire of `a`. -/
theorem fst_mem_of_mem_canonical [Fact p.Prime] {a : Coefficients p} {t : ℕ × ZMod p}
    (ht : t ∈ Opt.canonical a) : ∃ s ∈ a, s.1 = t.1 := by
  by_contra hn
  have hne : ∀ s ∈ a, s.1 ≠ t.1 := fun s hs e ↦ hn ⟨s, hs, e⟩
  have h1 := termsValue_update (fun _ ↦ (0 : ZMod p)) (1 : ZMod p) (v := t.1) (c := t.2)
    (sortedCoeffs_canonical a) ht
  rw [termsValue_canonical, termsValue_canonical, termsValue_update_of_not_mem _ _ hne,
    termsValue_update_of_not_mem _ _ hne, mul_one] at h1
  exact ne_zero_of_mem_canonical t ht (by simpa only [left_eq_add] using h1)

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

/-! ### Loops -/

/-- A property that every step of `foldl` over `l` keeps holds at its end. -/
theorem foldl_inv {α β : Type} (Q : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (b : β), (∀ b, ∀ a ∈ l, Q b → Q (f b a)) → Q b → Q (l.foldl f b)
  | [], _, _, hb => hb
  | a :: l, b, hf, hb => foldl_inv Q f l (f b a)
    (fun b' a' ha' ↦ hf b' a' (List.mem_cons_of_mem _ ha')) (hf b a List.mem_cons_self hb)

/-- A property that every step of `foldRange lo hi` keeps holds at its end. -/
theorem foldRange_inv {β : Type} (Q : β → Prop) {lo hi : ℕ} {init : β} {f : β → ℕ → β}
    (h0 : Q init) (hs : ∀ k acc, k < hi → Q acc → Q (f acc k)) :
    Q (Opt.foldRange lo hi init f) := by
  have key : ∀ d i acc, hi - i = d → Q acc → Q (Opt.foldRange.go hi f i acc) := by
    intro d
    induction d with
    | zero =>
      intro i acc hd hq
      rw [Opt.foldRange.go, if_neg (by omega)]
      exact hq
    | succ d ih =>
      intro i acc hd hq
      rw [Opt.foldRange.go, if_pos (by omega)]
      exact ih (i + 1) _ (by omega) (hs i acc (by omega) hq)
  exact key _ lo init rfl h0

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
    (hf : ∀ t ∈ f, t.1 < N) : Opt.UnionFind.Inv k N (forms.set! v (some f)) := by
  have hne : ∀ i : ℕ, v ≠ i → (forms.set! v (some f))[i]? = forms[i]? := by
    intro i hvi
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg hvi]
  have hself : (forms.set! v (some f))[v]?.join = some f ∨
      (forms.set! v (some f))[v]? = forms[v]? := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_pos rfl]
    by_cases hs : v < forms.size
    · exact .inl (by rw [if_pos hs, Option.join_some])
    · exact .inr (by rw [if_neg hs, Array.getElem?_eq_none (by omega)])
  refine ⟨fun i hi ↦ ?_, fun i g hg t ht ↦ ?_⟩
  · rw [hne i (by omega), h.inputs i hi]
  · by_cases hvi : v = i
    · subst hvi
      rcases hself with he | he
      · rw [he] at hg
        obtain rfl := Option.some.inj hg
        exact hf t ht
      · rw [he] at hg
        exact h.lt v g hg t ht
    · rw [hne i hvi] at hg
      exact h.lt i g hg t ht

/-- Under the invariant, `θ.coeffs a` is over wires below `N` when `a` is. -/
theorem _root_.Clap.Opt.UnionFind.lt_of_mem_coeffs [Fact p.Prime] {k N : ℕ}
    {θ : Opt.UnionFind.Subst p} (hθ : Opt.UnionFind.Inv k N θ.forms) {a : Coefficients p}
    (ha : ∀ t ∈ a, t.1 < N) {t : ℕ × ZMod p} (ht : t ∈ θ.coeffs a) : t.1 < N := by
  unfold Opt.UnionFind.Subst.coeffs at ht
  split at ht
  · refine Opt.UnionFind.lt_of_mem_substCoeffs (fun s hs u hu ↦ ?_) ht
    cases hf : θ.form? s.1 with
    | none =>
      rw [hf, Option.getD_none, List.mem_singleton] at hu
      rw [hu]
      exact ha s hs
    | some f =>
      rw [hf, Option.getD_some] at hu
      exact hθ.lt _ f hf u hu
  · obtain ⟨s, hs, e⟩ := fst_mem_of_mem_canonical ht
    exact e ▸ ha s hs

/-- `find.go` keeps the invariant, for any `one`, stack and fuel. -/
theorem _root_.Clap.Opt.UnionFind.Inv.find_go [Fact p.Prime] {k N : ℕ} (one : ZMod p) :
    ∀ (fuel : ℕ) (forms : Array (Option (Coefficients p))) (stack : List (ℕ × Bool)),
      Opt.UnionFind.Inv k N forms →
        Opt.UnionFind.Inv k N (Opt.UnionFind.Subst.find.go one forms stack fuel)
  | 0, forms, _, h => by
    rw [Opt.UnionFind.Subst.find.go.eq_1]
    exact h
  | fuel + 1, forms, [], h => by
    rw [Opt.UnionFind.Subst.find.go.eq_2]
    exact h
  | fuel + 1, forms, (v, ready) :: rest, h => by
    rw [Opt.UnionFind.Subst.find.go.eq_3]
    split
    · exact Opt.UnionFind.Inv.find_go one fuel _ _ h
    · rename_i f hf
      split
      · refine Opt.UnionFind.Inv.find_go one fuel _ _ (h.set ?_ fun t ht ↦ ?_)
        · by_contra hle
          rw [h.inputs v (by omega)] at hf
          cases hf
        · refine Opt.UnionFind.lt_of_mem_substCoeffs (fun s hs u hu ↦ ?_) ht
          cases hj : forms[s.1]?.join with
          | none =>
            rw [hj, Option.getD_none, List.mem_singleton] at hu
            rw [hu]
            exact h.lt v f hf s hs
          | some g =>
            rw [hj, Option.getD_some] at hu
            exact h.lt _ g hj u hu
      · dsimp only
        split
        · exact Opt.UnionFind.Inv.find_go one fuel _ _ h
        · exact Opt.UnionFind.Inv.find_go one fuel _ _ h

/-- `find` keeps the invariant. -/
theorem _root_.Clap.Opt.UnionFind.Inv.find [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (i : ℕ) : Opt.UnionFind.Inv k N (θ.find i).forms := by
  unfold Opt.UnionFind.Subst.find
  split
  · split
    · exact Opt.UnionFind.Inv.find_go 1 _ _ _ h
    · exact h
  · exact h

/-- `resolveCoeffs` keeps the invariant, and its form is over wires below `N` when `a` is. -/
theorem _root_.Clap.Opt.UnionFind.Inv.resolveCoeffs [Fact p.Prime] {k N : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N θ.forms) (a : Coefficients p) :
    Opt.UnionFind.Inv k N (θ.resolveCoeffs a).2.forms ∧
      ((∀ t ∈ a, t.1 < N) → ∀ t ∈ (θ.resolveCoeffs a).1, t.1 < N) := by
  unfold Opt.UnionFind.Subst.resolveCoeffs
  dsimp only
  have hθ := foldl_inv (fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Inv k N θ'.forms) _ a θ
    (fun θ' t _ h' ↦ h'.find t.1) h
  exact ⟨hθ, fun ha t ht ↦ Opt.UnionFind.lt_of_mem_coeffs hθ ha ht⟩

/-- `solve` keeps the invariant when `d` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.solve [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ) (uses : Array ℕ) {d : Coefficients p}
    (hd : ∀ t ∈ d, t.1 < N) : Opt.UnionFind.Inv k N (θ.solve k cap uses d).1.forms := by
  unfold Opt.UnionFind.Subst.solve
  split
  · exact h
  · dsimp only
    split
    · exact h
    · rename_i v c hvc
      obtain ⟨hmem, hk⟩ := foldl_inv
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
      refine h.set hk fun t ht ↦ ?_
      unfold Opt.scaled at ht
      dsimp only at ht
      obtain ⟨⟨i, c'⟩, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
      exact hd (i, c') (List.mem_filter.mp hs).1

/-- `union` keeps the invariant when `d` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.union [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ) (uses : Array ℕ) {d : Coefficients p}
    (hd : ∀ t ∈ d, t.1 < N) : Opt.UnionFind.Inv k N (θ.union k cap uses d).1.forms := by
  unfold Opt.UnionFind.Subst.union
  obtain ⟨h1, h2⟩ := h.resolveCoeffs d
  rcases hr : θ.resolveCoeffs d with ⟨d', θ'⟩
  rw [hr] at h1 h2
  exact h1.solve cap uses (h2 hd)

/-- `addAll` keeps the invariant when every equality is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.addAll [Fact p.Prime] {k N : ℕ}
    {acc : Opt.UnionFind.Subst p × Bool} (h : Opt.UnionFind.Inv k N acc.1.forms)
    {eqs : Array (Coefficients p)} (he : ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.addAll k acc eqs).1.forms := by
  unfold Opt.UnionFind.addAll
  refine foldIdx_of_inv
    (Q := fun acc' : Opt.UnionFind.Subst p × Bool ↦ Opt.UnionFind.Inv k N acc'.1.forms)
    (fun _ acc' ↦ Opt.UnionFind.Inv k N acc'.1.forms) h (fun i hi acc' ha ↦ ?_) fun _ ha ↦ ha
  obtain ⟨θ, changed⟩ := acc'
  dsimp only at ha ⊢
  have hu := ha.union 1 #[] (he _ (Array.getElem_mem hi))
  rcases hr : θ.union k 1 #[] eqs[i] with ⟨θ', r⟩
  rw [hr] at hu
  exact hu

/-! ### The gate sweep -/

/-- `walkNode` keeps the invariant of its substitution. -/
theorem _root_.Clap.Opt.UnionFind.Inv.walkNode [Fact p.Prime] {k N : ℕ}
    {acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N acc.2.forms)
    (σ : HashConsSt p) (one : ZMod p) (r : ℕ) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.walkNode σ one acc r).2.forms := by
  obtain ⟨⟨forms, polys, ids, index⟩, θ⟩ := acc
  unfold Opt.UnionFind.walkNode
  dsimp only at h ⊢
  split
  · exact h
  · exact h.find _
  · exact h
  · exact h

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

/-- When `l.mapM f` is `some vs`, the elements of `vs` are the values `f` gives on `l`. -/
theorem mapM_eq_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (vs : List β), l.mapM f = some vs →
      (∀ y ∈ vs, ∃ x ∈ l, f x = some y) ∧ ∀ x ∈ l, ∃ y ∈ vs, f x = some y
  | [], vs, h => by
    rw [List.mapM_nil] at h
    obtain rfl := Option.some.inj h
    exact ⟨fun y hy ↦ absurd hy List.not_mem_nil, fun x hx ↦ absurd hx List.not_mem_nil⟩
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      cases h
    | some b =>
      cases hl : l.mapM f with
      | none =>
        rw [hfa, hl] at h
        cases h
      | some bs =>
        rw [hfa, hl] at h
        obtain rfl := Option.some.inj h
        obtain ⟨h1, h2⟩ := mapM_eq_some_mem f l bs hl
        refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, List.mem_cons_self, hfa⟩
          · obtain ⟨x, hx, hxy⟩ := h1 y hy
            exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨b, List.mem_cons_self, hfa⟩
          · obtain ⟨y, hy, hxy⟩ := h2 x hx
            exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- The members of `l.zip (l.map F)` are the pairs `(a, F a)` for `a` in `l`. -/
theorem mem_zip_map_self {α β : Type} (F : α → β) :
    ∀ (l : List α) (x : α × β), x ∈ l.zip (l.map F) ↔ x.1 ∈ l ∧ x.2 = F x.1
  | [], x => by simp only [List.map_nil, List.zip_nil_left, List.not_mem_nil, false_and]
  | a :: l, x => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons, List.mem_cons, mem_zip_map_self F l x]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact .inl (Prod.ext h1 (h2.trans (congrArg F h1)))
      · exact .inr ⟨h1, h2⟩

/-- The equalities of `constants` are below `N` when the gate's slots are. -/
theorem _root_.Clap.Opt.UnionFind.lt_of_mem_constants [Fact p.Prime] {N start : ℕ} (g : Gate)
    (F : ExprRef → Option (Coefficients p)) (hN : start + gateSlots g ≤ N) (h0 : 0 < N) :
    ∀ e ∈ Opt.UnionFind.constants g g.args (g.args.map F) start, ∀ t ∈ e, t.1 < N := by
  unfold Opt.UnionFind.constants
  dsimp only
  split
  · rename_i outputs heq
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp heq
    obtain ⟨h1, h2⟩ := mapM_eq_some_mem _ _ vs hvs
    have hsize : (Opt.UnionFind.evalGate g vs).size = gateSlots g := by
      rw [evalGate_eq_gateWitness (val := fun e ↦ ((F e).bind Opt.constantOf?).getD 0)
        (fun y hy ↦ ?_) (fun e he ↦ ?_), size_gateWitness]
      · obtain ⟨x, hx, hxy⟩ := h1 y hy
        obtain ⟨-, hx2⟩ := (mem_zip_map_self F g.args x).mp hx
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hxy
        rw [← hx2, hc]
        rfl
      · obtain ⟨y, hy, hxy⟩ := h2 (e, F e) ((mem_zip_map_self F g.args (e, F e)).mpr ⟨he, rfl⟩)
        obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hxy
        exact ⟨c, hy⟩
    refine foldIdx_of_inv (Q := fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
      (fun _ eqs ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N) (fun e he ↦ absurd he (Array.not_mem_empty e))
      (fun i hi eqs heqs e he t ht ↦ ?_) fun _ h ↦ h
    rcases Array.mem_push.mp he with he | rfl
    · exact heqs e he t ht
    · rcases fst_mem_insertCoeff ht with h' | ⟨y, hy, h'⟩
      · rw [h']
        exact h0
      · rw [List.mem_singleton] at hy
        subst hy
        rw [← h']
        dsimp only
        omega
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
      refine foldIdx_of_inv (Q := fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N)
        (fun _ eqs ↦ ∀ e ∈ eqs, ∀ t ∈ e, t.1 < N) (fun e he ↦ absurd he (Array.not_mem_empty e))
        (fun i hi eqs heqs ↦ ?_) fun _ h ↦ h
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

/-- When `A`, `B` and `C` are over wires below `N`, so is their linear form. -/
theorem lt_of_mem_linearForm? [Fact p.Prime] {N : ℕ} {A B C L : Coefficients p}
    (hA : ∀ t ∈ A, t.1 < N) (hB : ∀ t ∈ B, t.1 < N) (hC : ∀ t ∈ C, t.1 < N)
    (h : Opt.linearForm? A B C = some L) : ∀ t ∈ L, t.1 < N := by
  have hs : ∀ (k : ZMod p) (a : Coefficients p), (∀ t ∈ a, t.1 < N) →
      ∀ t ∈ Opt.scaled k a, t.1 < N := by
    intro k a ha t ht
    unfold Opt.scaled at ht
    dsimp only at ht
    obtain ⟨⟨i, c⟩, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact ha (i, c) hs
  unfold Opt.linearForm? at h
  obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · unfold Opt.mulLinear? at hM
    split at hM
    · obtain rfl := Option.some.inj hM
      exact hs _ B hB t ht
    · obtain rfl := Option.some.inj hM
      exact hs _ A hA t ht
    · cases hM
  · unfold Opt.negated at ht
    dsimp only at ht
    obtain ⟨⟨i, c⟩, hs, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact hC (i, c) hs

/-- `visit` keeps the invariant when `q` is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.visit [Fact p.Prime] {k N : ℕ} {θ : Opt.UnionFind.Subst p}
    (h : Opt.UnionFind.Inv k N θ.forms) (cap : ℕ) (uses : Array ℕ) {q : NormalQuadratic p}
    (hq : ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) :
    Opt.UnionFind.Inv k N (Opt.UnionFind.visit k cap uses θ q).1.forms := by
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
    have hs := h3.solve cap uses hd
    split
    · rename_i θ' heq
      rw [heq] at hs
      exact hs
    · rename_i θ' heq
      rw [heq] at hs
      exact hs

/-- `sweep` keeps the invariant when every row is over wires below `N`. -/
theorem _root_.Clap.Opt.UnionFind.Inv.sweep [Fact p.Prime] {N : ℕ} {rows : Opt.Rows p}
    (hrows : ∀ q ∈ rows.rows, ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) (cap : ℕ) (uses : Array ℕ)
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv rows.numInputs N θ.forms)
    (seen : Array (Option (List ℕ))) :
    Opt.UnionFind.Inv rows.numInputs N (Opt.UnionFind.sweep rows cap uses θ seen).1.forms := by
  unfold Opt.UnionFind.sweep
  refine foldIdx_of_inv (Q := fun acc : Opt.UnionFind.Subst p × Array (Option (List ℕ)) × Bool ↦
      Opt.UnionFind.Inv rows.numInputs N acc.1.forms)
    (fun _ acc ↦ Opt.UnionFind.Inv rows.numInputs N acc.1.forms) h (fun i hi acc ha ↦ ?_)
    fun _ h ↦ h
  obtain ⟨θ, seen, changed⟩ := acc
  dsimp only at ha ⊢
  repeat' split
  all_goals first
    | exact ha
    | exact ha.visit cap uses (hrows _ (Array.getElem_mem hi))

/-- `flatten` keeps the invariant. -/
theorem _root_.Clap.Opt.UnionFind.Inv.flatten [Fact p.Prime] {k N : ℕ}
    {θ : Opt.UnionFind.Subst p} (h : Opt.UnionFind.Inv k N θ.forms) :
    Opt.UnionFind.Inv k N θ.flatten.forms :=
  foldRange_inv (fun θ' : Opt.UnionFind.Subst p ↦ Opt.UnionFind.Inv k N θ'.forms) h
    fun i _ _ h' ↦ h'.find i

/-- `build.go` keeps the invariant when the circuit has `N` wires and the rows are over them. -/
theorem _root_.Clap.Opt.UnionFind.Inv.build_go [Fact p.Prime] {N : ℕ} {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (hN : N = circuit.numVars rows.numInputs + 1)
    (hrows : ∀ q ∈ rows.rows, ∀ t ∈ q.A ++ q.B ++ q.C, t.1 < N) (uses : Array ℕ) :
    ∀ (n : ℕ) (θ : Opt.UnionFind.Subst p) (eqs elims : Array (Option (List ℕ))),
      Opt.UnionFind.Inv rows.numInputs N θ.forms →
        Opt.UnionFind.Inv rows.numInputs N
          (Opt.UnionFind.build.go circuit σ rows uses n θ eqs elims).forms
  | 0, θ, _, _, h => by
    rw [Opt.UnionFind.build.go.eq_1]
    exact h.flatten
  | n + 1, θ, eqs, elims, h => by
    rw [Opt.UnionFind.build.go.eq_2]
    have h' := ((h.gateSweep σ hN).sweep hrows 1 #[] eqs).sweep hrows Opt.UnionFind.cap uses elims
    dsimp only
    split
    · exact Opt.UnionFind.Inv.build_go hN hrows uses n _ _ _ h'
    · exact h'.flatten

/-- On well formed rows over the circuit's layout `build` gives forms with the invariant. -/
theorem _root_.Clap.Opt.UnionFind.inv_build [Fact p.Prime] {circuit : Circuit}
    {σ : HashConsSt p} {rows : Opt.Rows p} (hwf : rows.WF)
    (hw : rows.numWires = circuit.numVars rows.numInputs + 1) :
    Opt.UnionFind.Inv rows.numInputs rows.numWires (Opt.UnionFind.build circuit σ rows).forms := by
  unfold Opt.UnionFind.build
  refine Opt.UnionFind.Inv.build_go hw (fun q hq t ht ↦ hwf.lt_numWires hq ht) _ _ _ _ _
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
  rw [hn, Option.getD_none]
  show 1 * w i + 0 = w i
  rw [one_mul, add_zero]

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
