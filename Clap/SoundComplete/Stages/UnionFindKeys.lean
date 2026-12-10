import Clap.SoundComplete.Stages.UnionFindComplete

/-! Values of heap nodes, and the keys of `unionFind` worth them. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Values of nodes -/

/-- The value of node `r` when wire `s + 1` holds variable `s`, 0 past the heap. -/
def nodeVal [Fact p.Prime] (σ : HashConsSt p) (w : ℕ → ZMod p) (r : ℕ) : ZMod p :=
  match h : σ.exprs[r]? with
  | some (.c k) => k
  | some (.v s) => w (s + 1)
  | some (.binary_op l r' op) => Opt.Cfold.apply op (nodeVal σ w l) (nodeVal σ w r')
  | none => 0
termination_by r
decreasing_by
  · exact (lt_of_deref_eq_binOp h).1
  · exact (lt_of_deref_eq_binOp h).2

/-- `nodeVal` unfolds one step, by the node at `r`. -/
theorem nodeVal_eq [Fact p.Prime] (σ : HashConsSt p) (w : ℕ → ZMod p) (r : ℕ) :
    nodeVal σ w r = match σ.exprs[r]? with
      | some (.c k) => k
      | some (.v s) => w (s + 1)
      | some (.binary_op l r' op) => Opt.Cfold.apply op (nodeVal σ w l) (nodeVal σ w r')
      | none => 0 := by
  rw [nodeVal]
  split <;> rename_i h <;> rw [h]

/-- When wire `s + 1` holds each variable `s` of the store, `nodeVal` is the model's value. -/
theorem nodeVal_of_eval [Fact p.Prime] {Γ : VarStore p} {σ : HashConsSt p} {w : ℕ → ZMod p}
    (hΓ : ∀ s y, Γ[s]? = some y → w (s + 1) = y) :
    ∀ r v, [Γ, σ|r] = some v → nodeVal σ w r = v := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro v hv
    have hr := lt_of_eval_eq_some hv
    rw [nodeVal_eq]
    split
    · rename_i k hk
      rw [eval_eq_evalRec (e := ⦃r, σ⦄) hr, evalRec_c (e := ⦃r, σ⦄) hk] at hv
      exact Option.some.inj hv
    · rename_i s hs
      rw [eval_eq_evalRec (e := ⦃r, σ⦄) hr, evalRec_v (e := ⦃r, σ⦄) hs] at hv
      exact hΓ s v hv
    · rename_i l r' op hb
      have hw := lt_of_deref_eq_binOp (e := r) (σ := σ) hb
      obtain ⟨a, b, ha, hb', rfl⟩ :=
        eval_binary_eq_some hr hb (hw.1.trans hr) (hw.2.trans hr) hv
      rw [ih l hw.1 a ha, ih r' hw.2 b hb']
    · rename_i hn
      have := Array.getElem?_eq_none_iff.mp hn
      change r < σ.exprs.size at hr
      omega

/-! ### Values of linear forms and polynomials -/

/-- A form that `isZeroForm` accepts is worth 0. -/
theorem termsValue_of_isZeroForm (w : ℕ → ZMod p) {a : Coefficients p}
    (h : Opt.isZeroForm a = true) : termsValue w a = 0 := by
  unfold Opt.isZeroForm at h
  split at h
  · rfl
  · rename_i k
    rw [(ZMod.val_eq_zero k).mp (beq_iff_eq.mp h)]
    simp only [termsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_mul,
      add_zero]
  · cases h

/-- `Poly.scale k` multiplies the value by `k`. -/
theorem termsValue_poly_scale [Fact p.Prime] (f : ℕ × ℕ → ZMod p) (k : ZMod p) (a : Opt.Poly p) :
    termsValue f (Opt.Poly.scale k a) = k * termsValue f a := by
  unfold Opt.Poly.scale
  split
  · rename_i h
    rw [(ZMod.val_eq_zero k).mp (beq_iff_eq.mp h), zero_mul]
    rfl
  · exact termsValue_map_mul f k _ (fun _ _ ↦ rfl) a

/-- When ONE is 1 the form of `combine` is worth `apply op` of its operands' values. -/
theorem _root_.Clap.Opt.UnionFind.termsValue_combine [Fact p.Prime] {w : ℕ → ZMod p}
    (h0 : w 0 = 1) {op : BinaryOp} {la lb : Option (Coefficients p)} {a b : ZMod p}
    (ha : ∀ x, la = some x → termsValue w x = a) (hb : ∀ y, lb = some y → termsValue w y = b)
    {f : Coefficients p} (h : Opt.UnionFind.combine op la lb = some f) :
    termsValue w f = Opt.Cfold.apply op a b := by
  unfold Opt.UnionFind.combine at h
  split at h
  · rename_i x y
    cases h
    rw [termsValue_canonical, termsValue_append, ha x rfl, hb y rfl]
    rfl
  · rename_i x y
    cases h
    rw [termsValue_canonical, termsValue_append, ha x rfl,
      termsValue_map_mul w (-1) _ (fun _ _ ↦ by simp only [neg_mul, one_mul]) y, hb y rfl]
    simp only [Opt.Cfold.apply, neg_one_mul, sub_eq_add_neg]
  · rename_i x y
    rw [termsValue_mulLinear? h0 h, ha x rfl, hb y rfl]
    rfl
  · rename_i x
    split at h
    · rename_i hz
      cases h
      rw [← ha x rfl, termsValue_of_isZeroForm w hz]
      simp only [termsValue, List.map_nil, List.sum_nil, Opt.Cfold.apply, zero_mul]
    · cases h
  · rename_i y
    split at h
    · rename_i hz
      cases h
      rw [← hb y rfl, termsValue_of_isZeroForm w hz]
      simp only [termsValue, List.map_nil, List.sum_nil, Opt.Cfold.apply, mul_zero]
    · cases h
  · cases h

/-- When ONE is 1 the polynomial of `combinePoly` is worth `apply op` of its operands' values. -/
theorem termsValue_combinePoly [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1) {op : BinaryOp}
    {la lb : Option (Coefficients p)} {pa pb : Option (Opt.Poly p)} {a b : ZMod p}
    (ha : ∀ x, la = some x → termsValue w x = a) (hb : ∀ y, lb = some y → termsValue w y = b)
    (hpa : ∀ g, pa = some g → termsValue (fun m ↦ w m.1 * w m.2) g = a)
    (hpb : ∀ g, pb = some g → termsValue (fun m ↦ w m.1 * w m.2) g = b)
    {g : Opt.Poly p} (h : Opt.combinePoly op la lb pa pb = some g) :
    termsValue (fun m ↦ w m.1 * w m.2) g = Opt.Cfold.apply op a b := by
  have hpo : ∀ (l : Option (Coefficients p)) (f : Option (Opt.Poly p)) (v : ZMod p),
      (∀ x, l = some x → termsValue w x = v) →
      (∀ g, f = some g → termsValue (fun m ↦ w m.1 * w m.2) g = v) →
      ∀ g, (f <|> l.map Opt.Poly.ofCoeffs) = some g →
        termsValue (fun m ↦ w m.1 * w m.2) g = v := by
    intro l f v hl hf g hg
    cases f with
    | some f => exact hf g hg
    | none =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [termsValue_ofCoeffs h0, hl x hx]
  unfold Opt.combinePoly at h
  dsimp only at h
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.mp h
  cases op
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [termsValue_poly_add, hpo la pa a ha hpa x hx, hpo lb pb b hb hpb y hy]
    rfl
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [termsValue_poly_sub, hpo la pa a ha hpa x hx, hpo lb pb b hb hpb y hy]
    rfl
  · rcases la with _ | x <;> rcases lb with _ | y <;> dsimp only at h
    · cases h
    · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp h
      have hkb := termsValue_of_constantOf? w hk
      rw [h0, mul_one, hb y rfl] at hkb
      rw [termsValue_poly_scale, hpa g' hg', hkb, mul_comm]
      rfl
    · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp h
      have hka := termsValue_of_constantOf? w hk
      rw [h0, mul_one, ha x rfl] at hka
      rw [termsValue_poly_scale, hpb g' hg', hka]
      rfl
    · split at h
      · cases h
        rw [termsValue_poly_mul, ha x rfl, hb y rfl]
        rfl
      · cases h

/-! ### Keys -/

deriving instance ReflBEq, LawfulBEq for Opt.UnionFind.NodeKey

/-- The value of a key under `w`, where a binary key's operands are nodes of `σ`. -/
def _root_.Clap.Opt.UnionFind.NodeKey.val [Fact p.Prime] (σ : HashConsSt p) (w : ℕ → ZMod p) :
    Opt.UnionFind.NodeKey p → ZMod p
  | .form f => termsValue w f
  | .poly g => termsValue (fun m ↦ w m.1 * w m.2) g
  | .binary op a b => Opt.Cfold.apply op (nodeVal σ w a) (nodeVal σ w b)

/-- Every form, polynomial, first node and key in `keys` is worth its node under `w`. -/
structure _root_.Clap.Opt.UnionFind.KeysSound [Fact p.Prime] (σ : HashConsSt p) (w : ℕ → ZMod p)
    (keys : Opt.UnionFind.Keys p) : Prop where
  /-- `forms` has a slot for each walked node. -/
  forms_size : keys.forms.size = keys.ids.size
  /-- `polys` has a slot for each walked node. -/
  polys_size : keys.polys.size = keys.ids.size
  /-- Each form is worth its node. -/
  forms : ∀ r f, keys.forms[r]?.join = some f → termsValue w f = nodeVal σ w r
  /-- Each polynomial is worth its node. -/
  polys : ∀ r g, keys.polys[r]?.join = some g →
    termsValue (fun m ↦ w m.1 * w m.2) g = nodeVal σ w r
  /-- Each node is worth its first node with the same key. -/
  ids : ∀ r j, keys.ids[r]? = some j → nodeVal σ w j = nodeVal σ w r
  /-- Each key in the index is worth its node. -/
  index : ∀ (k : Opt.UnionFind.NodeKey p) j, keys.index[k]? = some j → k.val σ w = nodeVal σ w j

/-- `KeysSound` holds for the empty keys. -/
theorem _root_.Clap.Opt.UnionFind.KeysSound.empty [Fact p.Prime] (σ : HashConsSt p)
    (w : ℕ → ZMod p) : Opt.UnionFind.KeysSound σ w {} := by
  refine ⟨rfl, rfl, fun r f h ↦ ?_, fun r g h ↦ ?_, fun r j h ↦ ?_, fun k j h ↦ ?_⟩
  · simp only [List.size_toArray, List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
      Option.join_none, reduceCtorEq] at h
  · simp only [List.size_toArray, List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
      Option.join_none, reduceCtorEq] at h
  · simp only [List.size_toArray, List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
      reduceCtorEq] at h
  · simp only [Std.HashMap.not_mem_empty, not_false_eq_true, getElem?_neg, reduceCtorEq] at h

/-- Pushing a form, a polynomial and a key worth the next node keeps `KeysSound`. -/
theorem _root_.Clap.Opt.UnionFind.KeysSound.push [Fact p.Prime] {σ : HashConsSt p}
    {w : ℕ → ZMod p} {keys : Opt.UnionFind.Keys p} (hk : Opt.UnionFind.KeysSound σ w keys)
    {form : Option (Coefficients p)} {poly : Option (Opt.Poly p)}
    {key : Opt.UnionFind.NodeKey p}
    (hf : ∀ f, form = some f → termsValue w f = nodeVal σ w keys.ids.size)
    (hg : ∀ g, poly = some g → termsValue (fun m ↦ w m.1 * w m.2) g = nodeVal σ w keys.ids.size)
    (hkey : key.val σ w = nodeVal σ w keys.ids.size) :
    Opt.UnionFind.KeysSound σ w
      ⟨keys.forms.push form, keys.polys.push poly,
        keys.ids.push ((keys.index.getThenInsertIfNew? key keys.ids.size).1.getD keys.ids.size),
        (keys.index.getThenInsertIfNew? key keys.ids.size).2⟩ := by
  obtain ⟨hfs, hps, hfo, hpo, hid, hix⟩ := hk
  refine ⟨by rw [Array.size_push, Array.size_push, hfs],
    by rw [Array.size_push, Array.size_push, hps], fun r f h ↦ ?_, fun r g h ↦ ?_, fun r j h ↦ ?_,
    fun k j h ↦ ?_⟩
  · rw [Array.getElem?_push] at h
    split at h
    · rename_i hr
      subst hr
      rw [hfs]
      exact hf f (by simpa only [Option.join_some] using h)
    · exact hfo r f h
  · rw [Array.getElem?_push] at h
    split at h
    · rename_i hr
      subst hr
      rw [hps]
      exact hg g (by simpa only [Option.join_some] using h)
    · exact hpo r g h
  · rw [Array.getElem?_push] at h
    split at h
    · rename_i hr
      subst hr
      obtain rfl := Option.some.inj h
      rw [Std.HashMap.getThenInsertIfNew?_fst]
      cases he : keys.index[key]? with
      | none => rfl
      | some j => rw [Option.getD_some, ← hix key j he, hkey]
    · exact hid r j h
  · rw [Std.HashMap.getThenInsertIfNew?_snd, Std.HashMap.getElem?_insertIfNew] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      rw [← beq_iff_eq.mp hc.1, hkey]
    · exact hix k j h

/-! ### Walking the nodes -/

/-- `walkNode` keeps `Fixes`, for any `one`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.walkNode [Fact p.Prime] {w : ℕ → ZMod p}
    {acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p} (h : Opt.UnionFind.Fixes w acc.2.forms)
    (σ : HashConsSt p) (one : ZMod p) (r : ℕ) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.walkNode σ one acc r).2.forms := by
  obtain ⟨⟨forms, polys, ids, index⟩, θ⟩ := acc
  unfold Opt.UnionFind.walkNode
  dsimp only at h ⊢
  split
  · exact h
  · exact h.find _
  · exact h
  · exact h

/-- Walking the next node keeps `KeysSound` and adds its id when ONE is 1 and `Fixes` holds. -/
theorem _root_.Clap.Opt.UnionFind.KeysSound.walkNode [Fact p.Prime] {σ : HashConsSt p}
    {w : ℕ → ZMod p} (h0 : w 0 = 1) {acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p}
    (hk : Opt.UnionFind.KeysSound σ w acc.1) (hθ : Opt.UnionFind.Fixes w acc.2.forms) :
    Opt.UnionFind.KeysSound σ w (Opt.UnionFind.walkNode σ 1 acc acc.1.ids.size).1 ∧
      (Opt.UnionFind.walkNode σ 1 acc acc.1.ids.size).1.ids.size = acc.1.ids.size + 1 := by
  obtain ⟨⟨forms, polys, ids, index⟩, θ⟩ := acc
  dsimp only at hk hθ ⊢
  unfold Opt.UnionFind.walkNode
  dsimp only
  split
  · rename_i k hd
    have hv : nodeVal σ w ids.size = k := by rw [nodeVal_eq, hd]
    have hf : termsValue w (if k.val == 0 then [] else [(0, k)]) = k := by
      split
      · rename_i hz
        rw [(ZMod.val_eq_zero k).mp (beq_iff_eq.mp hz)]
        rfl
      · simp only [termsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, h0, mul_one]
    refine ⟨hk.push (fun f h ↦ ?_) (fun g h ↦ by cases h) (by rw [hv]; exact hf),
      Array.size_push ..⟩
    obtain rfl := Option.some.inj h
    rw [hv, hf]
  · rename_i s hd
    have hv : nodeVal σ w ids.size = w (s + 1) := by rw [nodeVal_eq, hd]
    have hf := (hθ.find (s + 1)).getD (s + 1)
    rw [evalCoeffs_eq_termsValue] at hf
    refine ⟨hk.push (fun f h ↦ ?_) (fun g h ↦ by cases h) (by rw [hv]; exact hf),
      Array.size_push ..⟩
    obtain rfl := Option.some.inj h
    rw [hv]
    exact hf
  · rename_i l r' op hd
    have hv : nodeVal σ w ids.size = Opt.Cfold.apply op (nodeVal σ w l) (nodeVal σ w r') := by
      rw [nodeVal_eq, hd]
    generalize hF : (Opt.UnionFind.combine op forms[l]?.join forms[r']?.join).filter
      (·.length ≤ Opt.UnionFind.maxTerms) = form
    generalize hP : (if form.isNone then Opt.combinePoly op forms[l]?.join forms[r']?.join
      polys[l]?.join polys[r']?.join else none) = poly
    have hf : ∀ f, form = some f → termsValue w f = nodeVal σ w ids.size := by
      intro f h
      rw [← hF] at h
      rw [hv]
      exact Opt.UnionFind.termsValue_combine h0 (hk.forms l) (hk.forms r')
        (Option.filter_eq_some_iff.mp h).1
    have hg : ∀ g, poly = some g →
        termsValue (fun m ↦ w m.1 * w m.2) g = nodeVal σ w ids.size := by
      intro g h
      rw [← hP] at h
      split at h
      · rw [hv]
        exact termsValue_combinePoly h0 (hk.forms l) (hk.forms r') (hk.polys l) (hk.polys r') h
      · cases h
    refine ⟨hk.push hf hg ?_, Array.size_push ..⟩
    rcases form with _ | f
    · rcases poly with _ | g
      · have hl : nodeVal σ w (ids[l]?.getD l) = nodeVal σ w l := by
          cases h : ids[l]? with
          | none => rfl
          | some j => exact hk.ids l j h
        have hr : nodeVal σ w (ids[r']?.getD r') = nodeVal σ w r' := by
          cases h : ids[r']? with
          | none => rfl
          | some j => exact hk.ids r' j h
        rw [hv]
        simp only [Opt.UnionFind.NodeKey.val, hl, hr]
      · exact hg g rfl
    · exact hf f rfl
  · rename_i hd
    have hv : nodeVal σ w ids.size = 0 := by rw [nodeVal_eq, hd]
    refine ⟨hk.push (fun f h ↦ by cases h) (fun g h ↦ by cases h) ?_, Array.size_push ..⟩
    simp only [Opt.UnionFind.NodeKey.val, hv, Opt.Cfold.apply, add_zero]

/-- A property of the index that every step of `foldRange lo hi` keeps holds at `max lo hi`. -/
theorem foldRange_induction_from {β : Type} (P : ℕ → β → Prop) {lo hi : ℕ} {init : β}
    {f : β → ℕ → β} (h0 : P lo init)
    (hs : ∀ k acc, lo ≤ k → k < hi → P k acc → P (k + 1) (f acc k)) :
    P (max lo hi) (Opt.foldRange lo hi init f) := by
  have key : ∀ d i acc, hi - i = d → lo ≤ i → P i acc →
      P (max i hi) (Opt.foldRange.go hi f i acc) := by
    intro d
    induction d with
    | zero =>
      intro i acc hd hli hp
      rw [Opt.foldRange.go, if_neg (by omega), show max i hi = i by omega]
      exact hp
    | succ d ih =>
      intro i acc hd hli hp
      rw [Opt.foldRange.go, if_pos (by omega)]
      have := ih (i + 1) (f acc i) (by omega) (by omega) (hs i acc hli (by omega) hp)
      rwa [show max (i + 1) hi = max i hi by omega] at this
  exact key _ lo init rfl le_rfl h0

/-- Walking the nodes below `hi` keeps `KeysSound` and `Fixes` and adds their ids when ONE is 1. -/
theorem _root_.Clap.Opt.UnionFind.KeysSound.foldRange [Fact p.Prime] {σ : HashConsSt p}
    {w : ℕ → ZMod p} (h0 : w 0 = 1) {acc : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p}
    (hk : Opt.UnionFind.KeysSound σ w acc.1) (hθ : Opt.UnionFind.Fixes w acc.2.forms) (hi : ℕ) :
    Opt.UnionFind.KeysSound σ w
        (Opt.foldRange acc.1.ids.size hi acc (Opt.UnionFind.walkNode σ 1)).1 ∧
      Opt.UnionFind.Fixes w
        (Opt.foldRange acc.1.ids.size hi acc (Opt.UnionFind.walkNode σ 1)).2.forms ∧
      (Opt.foldRange acc.1.ids.size hi acc (Opt.UnionFind.walkNode σ 1)).1.ids.size =
        max acc.1.ids.size hi := by
  have := foldRange_induction_from
    (fun k (acc' : Opt.UnionFind.Keys p × Opt.UnionFind.Subst p) ↦ acc'.1.ids.size = k ∧
      Opt.UnionFind.KeysSound σ w acc'.1 ∧ Opt.UnionFind.Fixes w acc'.2.forms)
    (lo := acc.1.ids.size) (hi := hi) (init := acc) (f := Opt.UnionFind.walkNode σ 1)
    ⟨rfl, hk, hθ⟩ fun k acc' _ _ hP ↦ by
      obtain ⟨hs, hk', hθ'⟩ := hP
      subst hs
      obtain ⟨h1, h2⟩ := hk'.walkNode h0 hθ'
      exact ⟨h2, h1, hθ'.walkNode σ 1 _⟩
  exact ⟨this.2.1, this.2.2, this.1⟩

end Clap.SoundComplete
