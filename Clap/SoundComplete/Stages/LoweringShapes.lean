import Clap.SoundComplete.Stages.LoweringValues

/-! Every row of the lowering has sorted wire ids up to `numVars` and no zero coefficient. -/

namespace Clap.SoundComplete

open ConstraintSystem Clap.Serialize HashConsM

variable {p : Nat} [Fact (Nat.Prime p)]

/-! ### Shapes of linear forms -/

/-- Sorted wire ids up to `m`, with nonzero coefficients. -/
def ShapedCoeffs (m : Nat) (a : Coefficients p) : Prop :=
  SortedCoeffs a ∧ ∀ x ∈ a, x.2 ≠ 0 ∧ x.1 ≤ m

/-- The empty list is shaped. -/
theorem shaped_nil (m : Nat) : ShapedCoeffs (p := p) m [] := ⟨List.Pairwise.nil, by simp⟩

/-- A term of an insertion is a term of the list or a nonzero term at the inserted wire. -/
theorem mem_insertCoeff {i : Nat} {v : ZMod p} {x : Nat × ZMod p} :
    ∀ {a : Coefficients p}, x ∈ insertCoeff i v a → x ∈ a ∨ (x.1 = i ∧ x.2 ≠ 0)
  | [], h => by
    simp only [insertCoeff] at h
    split at h
    · simp at h
    · rename_i hv
      simp only [List.mem_singleton] at h
      subst h
      exact .inr ⟨rfl, by simpa using hv⟩
  | (j, w) :: ys, h => by
    simp only [insertCoeff] at h
    split at h
    · split at h
      · exact .inl h
      · rename_i hv
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact .inr ⟨rfl, by simpa using hv⟩
        · exact .inl (by simpa using h)
    · split at h
      · rename_i hij
        have hij : i = j := by simpa using hij
        split at h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rename_i hvw
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inr ⟨hij.symm, by simpa using hvw⟩
          · exact .inl (List.mem_cons_of_mem _ h)
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact .inl List.mem_cons_self
        · rcases mem_insertCoeff h with h' | h'
          · exact .inl (List.mem_cons_of_mem _ h')
          · exact .inr h'

/-- Inserting at a wire up to `m` keeps a list shaped. -/
theorem shaped_insertCoeff {m i : Nat} {v : ZMod p} {a : Coefficients p} (hi : i ≤ m)
    (ha : ShapedCoeffs m a) : ShapedCoeffs m (insertCoeff i v a) :=
  ⟨sortedCoeffs_insertCoeff i v ha.1, fun x hx ↦
    (mem_insertCoeff hx).elim (ha.2 x) fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁ ▸ hi⟩⟩

/-- Adding a shaped list into a shaped list keeps it shaped. -/
theorem shaped_addCoeffsInto {m : Nat} {a b : Coefficients p} (ha : ShapedCoeffs m a)
    (hb : ShapedCoeffs m b) : ShapedCoeffs m (addCoeffsInto a b) := by
  unfold addCoeffsInto
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (shaped_insertCoeff (hb.2 x List.mem_cons_self).2 ha)
      ⟨hb.1.of_cons, fun y hy ↦ hb.2 y (List.mem_cons_of_mem _ hy)⟩

/-- Scaling keeps a list shaped. -/
theorem shaped_scaleCoeffs {m : Nat} (k : ZMod p) {a : Coefficients p} (ha : ShapedCoeffs m a) :
    ShapedCoeffs m (scaleCoeffs k a) := by
  refine ⟨sortedCoeffs_scaleCoeffs k ha.1, fun x hx ↦ ?_⟩
  unfold scaleCoeffs at hx
  rw [List.mem_filter, List.mem_map] at hx
  obtain ⟨⟨y, hy, rfl⟩, hne⟩ := hx
  exact ⟨by simpa using hne, (ha.2 y hy).2⟩

/-- A constant is shaped. -/
theorem shaped_constantCoeffs (m : Nat) (k : ZMod p) : ShapedCoeffs m (constantCoeffs k) :=
  shaped_insertCoeff (Nat.zero_le _) (shaped_nil m)

/-- A variable below `m` is shaped. -/
theorem shaped_variableCoeffs {m i : Nat} (hi : i < m) :
    ShapedCoeffs (p := p) m (variableCoeffs i) :=
  ⟨sortedCoeffs_variableCoeffs i, by simp [variableCoeffs]; omega⟩

namespace ScaledCoeffs

open ConstraintSystem.ScaledCoeffs

/-- The terms of a scaled form are shaped. -/
def _root_.Clap.ConstraintSystem.ScaledCoeffs.Shaped (m : Nat) (s : ScaledCoeffs p) : Prop :=
  ShapedCoeffs m s.terms

/-- The list of a shaped scaled form is shaped. -/
theorem shaped_toCoeffs {m : Nat} {s : ScaledCoeffs p} (hs : s.Shaped m) :
    ShapedCoeffs m s.toCoeffs := by
  rcases s with ⟨_ | ⟨k, kinv⟩, terms⟩
  · exact hs
  · exact shaped_scaleCoeffs k hs

/-- The scaled form of a shaped list is shaped. -/
theorem shaped_ofCoeffs {m : Nat} {a : Coefficients p} (ha : ShapedCoeffs m a) :
    (ofCoeffs a).Shaped m := ha

/-- Scaling keeps a scaled form shaped. -/
theorem shaped_smul {m : Nat} (k kinv : ZMod p) {s : ScaledCoeffs p} (hs : s.Shaped m) :
    (s.smul k kinv).Shaped m := by
  unfold smul
  split
  · exact shaped_nil m
  · rcases s with ⟨_ | ⟨a, ainv⟩, terms⟩ <;> exact hs

/-- Negating keeps a scaled form shaped. -/
theorem shaped_neg {m : Nat} {s : ScaledCoeffs p} (hs : s.Shaped m) : s.neg.Shaped m :=
  shaped_smul _ _ hs

/-- Adding a shaped scaled form into a shaped one keeps it shaped. -/
theorem shaped_addInto {m : Nat} {big small : ScaledCoeffs p} (hb : big.Shaped m)
    (hs : small.Shaped m) : (big.addInto small).Shaped m := by
  unfold addInto
  split
  · exact hb
  · refine shaped_addCoeffsInto hb ?_
    unfold relativeTerms
    split <;> first | exact hs | exact shaped_scaleCoeffs _ hs

/-- The sum of two shaped scaled forms is shaped. -/
theorem shaped_add {m : Nat} {a b : ScaledCoeffs p} (ha : a.Shaped m) (hb : b.Shaped m) :
    (a.add b).Shaped m := by
  unfold add
  split
  · exact shaped_addInto ha hb
  · exact shaped_addInto hb ha

/-- The difference of two shaped scaled forms is shaped. -/
theorem shaped_sub {m : Nat} {a b : ScaledCoeffs p} (ha : a.Shaped m) (hb : b.Shaped m) :
    (a.sub b).Shaped m :=
  shaped_add ha (shaped_neg hb)

/-- Normalizing keeps a scaled form shaped. -/
theorem shaped_normalized? {m : Nat} {s s' : ScaledCoeffs p} (hs : s.Shaped m)
    (h : s.normalized? = some s') : s'.Shaped m := by
  unfold normalized? at h
  rcases s with ⟨_ | ⟨k, kinv⟩, terms⟩ <;> simp at h
  subst h
  exact shaped_toCoeffs hs

/-- Normalizing when possible keeps a scaled form shaped. -/
theorem shaped_normalizedGetD {m : Nat} {s : ScaledCoeffs p} (hs : s.Shaped m) :
    (s.normalized?.getD s).Shaped m := by
  cases h : s.normalized? with
  | none => exact hs
  | some s' => exact shaped_normalized? hs h

end ScaledCoeffs

/-- Every scaled part of a form is shaped. -/
def _root_.Clap.ConstraintSystem.Form.Shaped (m : Nat) : Form p → Prop
  | .inl a => a.Shaped m
  | .inr q => q.A.Shaped m ∧ q.B.Shaped m ∧ q.C.Shaped m

/-- Normalizing keeps a form shaped. -/
theorem Form.shaped_normalized? {m : Nat} {f f' : Form p} (hf : f.Shaped m)
    (h : f.normalized? = some f') : f'.Shaped m := by
  rcases f with a | ⟨a, b, c⟩
  · simp only [Form.normalized?, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    exact ScaledCoeffs.shaped_normalized? hf ha'
  · simp only [Form.normalized?] at h
    split at h
    · cases h
    · cases h
      exact ⟨ScaledCoeffs.shaped_normalizedGetD hf.1, ScaledCoeffs.shaped_normalizedGetD hf.2.1,
        ScaledCoeffs.shaped_normalizedGetD hf.2.2⟩

/-! ### Each step keeps the shapes -/

/-- A multiple of a shaped form by a constant is shaped. -/
theorem mulByConstant_shaped {m : Nat} {k : ZMod p} {x res : Form p} {s s' : QuadraticSt p}
    (hx : x.Shaped m) (h : (mulByConstant k x).run s = .ok (res, s')) : res.Shaped m := by
  unfold mulByConstant at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact shaped_nil m
  · obtain ⟨kinv, s₁, h₁, h⟩ := run_bind_ok h
    rcases x with a | ⟨a, b, c⟩
    · obtain ⟨rfl, rfl⟩ := run_pure_ok h
      exact ScaledCoeffs.shaped_smul _ _ hx
    · obtain ⟨rfl, rfl⟩ := run_pure_ok h
      exact ⟨ScaledCoeffs.shaped_smul _ _ hx.1, hx.2.1, ScaledCoeffs.shaped_smul _ _ hx.2.2⟩

/-- A sum of shaped forms that leaves no share site is shaped. -/
theorem addQuadratic_shaped {m n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (hc : Clean s) (hx : x.Shaped m) (hy : y.Shaped m)
    (h : (addQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    res.Shaped m := by
  unfold addQuadratic at h
  rcases x with a | ⟨a, b, c⟩ <;> rcases y with l | ⟨a', b', c'⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ScaledCoeffs.shaped_add hx hy
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨hy.1, hy.2.1, ScaledCoeffs.shaped_sub hy.2.2 hx⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨hx.1, hx.2.1, ScaledCoeffs.shaped_sub hx.2.2 hy⟩
  · dsimp only at h
    split at h
    · exact mulByConstant_shaped hx h
    · exact absurd hs' (quadratic_pair_sites hc _ _ h)

/-- A difference of shaped forms that leaves no share site is shaped. -/
theorem subQuadratic_shaped {m n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (hc : Clean s) (hx : x.Shaped m) (hy : y.Shaped m)
    (h : (subQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    res.Shaped m := by
  unfold subQuadratic at h
  rcases x with a | ⟨a, b, c⟩ <;> rcases y with l | ⟨a', b', c'⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ScaledCoeffs.shaped_sub hx hy
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨ScaledCoeffs.shaped_neg hy.1, hy.2.1,
      ScaledCoeffs.shaped_neg (ScaledCoeffs.shaped_add hy.2.2 hx)⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨hx.1, hx.2.1, ScaledCoeffs.shaped_add hx.2.2 hy⟩
  · dsimp only at h
    split at h
    · obtain ⟨rfl, rfl⟩ := run_pure_ok h
      exact shaped_nil m
    · exact absurd hs' (quadratic_pair_sites hc _ _ h)

/-- The tail of a product of shaped forms that leaves no share site is shaped. -/
theorem mulTail_shaped {m n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (hc : Clean s) (hx : x.Shaped m) (hy : y.Shaped m) (hlr : lr = rr → x = y)
    (h : (do
      let s ← get
      reportSite asn node BinaryOp.mul
          ((if (Sum.isRight x && !s.assumed.contains lr) = true then #[lr] else #[]) ++
            if (Sum.isRight y && !s.assumed.contains rr && rr != lr) = true then #[rr] else #[])
      let a ← assumeShared n lr x
      let b ← assumeShared n rr y
      pure (Sum.inr { A := a, B := b, C := ScaledCoeffs.ofCoeffs [] }) :
        QuadraticM p (Form p)).run s = .ok (res, s'))
    (hs' : s'.sites = #[]) : res.Shaped m := by
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
  obtain ⟨a, s₂, h₂, h⟩ := run_bind_ok h
  obtain ⟨b, s₃, h₃, h⟩ := run_bind_ok h
  obtain ⟨rfl, rfl⟩ := run_pure_ok h
  obtain ⟨_, hops⟩ := (reportSite_ok h₁).2.2.2.2
    (by rw [← assumeShared_sites h₂, ← assumeShared_sites h₃]; exact hs')
  have hnot : ∀ r, s.assumed.contains r = false := fun r ↦ by
    simpa [Std.HashMap.contains_iff_mem] using hc.assumed r
  simp only [hnot, Bool.not_false, Bool.and_true, Array.append_eq_empty_iff, ite_eq_right_iff]
    at hops
  obtain ⟨hxl, hyl⟩ := hops
  rcases x with a' | q
  · rcases y with b' | q'
    · obtain ⟨rfl, rfl⟩ := assumeShared_inl h₂
      obtain ⟨rfl, rfl⟩ := assumeShared_inl h₃
      exact ⟨hx, hy, shaped_nil m⟩
    · simp at hyl
      exact absurd (hlr hyl.symm) (by simp)
  · simp at hxl

/-- A product of shaped forms that leaves no share site is shaped. -/
theorem mulQuadratic_shaped {m n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (hc : Clean s) (hx : x.Shaped m) (hy : y.Shaped m) (hlr : lr = rr → x = y)
    (h : (mulQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    res.Shaped m := by
  unfold mulQuadratic at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact mulByConstant_shaped hy h
    | exact mulByConstant_shaped hx h
    | exact mulTail_shaped hc hx hy hlr h hs'

/-! ### The traversal keeps the shapes -/

section Loop

variable {σ : HashConsSt p} (numVars : Nat)

/-- Every memo entry is well formed and shaped. -/
def MemoShaped (s : QuadraticSt p) : Prop :=
  ∀ (ref : Nat) (f : Form p), s.memo[ref]? = some f → f.WF ∧ f.Shaped numVars

/-- Inserting a well formed shaped form keeps `MemoShaped`. -/
theorem memoShaped_insert {s : QuadraticSt p} (hm : MemoShaped numVars s) {ref : Nat} {f : Form p}
    (hw : f.WF) (hf : f.Shaped numVars) :
    MemoShaped numVars { s with memo := s.memo.insert ref f } := by
  intro ref' f' h
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at h
  split at h
  · cases h
    exact ⟨hw, hf⟩
  · exact hm ref' f' h

/-- A traversal that leaves no share site keeps the state clean and `MemoShaped`, and adds no row.
-/
theorem loop_shaped (assertion : Nat) (frames : List QuadraticFrame) (s s' : QuadraticSt p)
    (h : (normalQuadraticLoop σ numVars assertion frames).run s = .ok ((), s'))
    (hs' : s'.sites = #[]) (hc : Clean s) (hm : MemoShaped numVars s) :
    Clean s' ∧ MemoShaped numVars s' ∧ s'.rows = s.rows := by
  fun_induction normalQuadraticLoop σ numVars assertion frames generalizing s s'
  case case1 =>
    obtain ⟨-, rfl⟩ := run_pure_ok h
    exact ⟨hc, hm, rfl⟩
  case case2 ref rest ih2 ih1 =>
    obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    split at h
    · rename_i form hform
      dsimp only at h
      split at h
      · rename_i form' hform'
        obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
        cases run_modify_ok h₁
        obtain ⟨hw, hf⟩ := hm ref form hform
        have hm₁ : MemoShaped numVars { s with memo := s.memo.insert ref form' } :=
          memoShaped_insert numVars hm (Form.normalized?_spec (fun _ ↦ 0) hw hform').1
            (Form.shaped_normalized? hf hform')
        obtain ⟨h₂, h₃, h₄⟩ := ih2 _ _ h hs' ⟨hc.assumed, hc.inverses⟩ hm₁
        exact ⟨h₂, h₃, h₄⟩
      · exact ih2 _ _ h hs' hc hm
    · split at h
      · cases h
      · rename_i k hk
        obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
        cases run_modify_ok h₁
        have hm₁ : MemoShaped numVars
            { s with memo := s.memo.insert ref (.inl (.ofCoeffs (constantCoeffs k))) } :=
          memoShaped_insert numVars hm (ScaledCoeffs.wf_ofCoeffs _)
            (shaped_constantCoeffs numVars k)
        obtain ⟨h₂, h₃, h₄⟩ := ih2 _ _ h hs' ⟨hc.assumed, hc.inverses⟩ hm₁
        exact ⟨h₂, h₃, h₄⟩
      · rename_i i hi
        split at h
        · rename_i hlt
          obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
          cases run_modify_ok h₁
          have hm₁ : MemoShaped numVars
              { s with memo := s.memo.insert ref (.inl (.ofCoeffs (variableCoeffs i))) } :=
            memoShaped_insert numVars hm (ScaledCoeffs.wf_ofCoeffs _) (shaped_variableCoeffs hlt)
          obtain ⟨h₂, h₃, h₄⟩ := ih2 _ _ h hs' ⟨hc.assumed, hc.inverses⟩ hm₁
          exact ⟨h₂, h₃, h₄⟩
        · cases h
      · rename_i l r op hop
        exact ih1 l r op hop _ _ h hs' hc hm
  case case3 ref l r op rest ih1 =>
    obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    split at h
    · rename_i a b ha hb
      dsimp only at h
      obtain ⟨hwa, hfa⟩ := hm l a ha
      obtain ⟨hwb, hfb⟩ := hm r b hb
      have hlr : l = r → a = b := by
        rintro rfl
        rw [ha] at hb
        exact Option.some.inj hb
      split at h <;>
      · obtain ⟨res, s₁, h₁, h⟩ := run_bind_ok h
        obtain ⟨_, s₂, h₂, h⟩ := run_bind_ok h
        cases run_modify_ok h₂
        have hs₂ := loop_mono numVars assertion rest _ _ h hs'
        have hs₁ : s₁.sites = #[] := hs₂
        obtain ⟨kept, hw, -⟩ : Kept s s₁ ∧ res.WF ∧ _ := by
          first
            | exact addQuadratic_ok (fun _ ↦ 1) hc hwa hwb hlr h₁ hs₁
            | exact subQuadratic_ok (fun _ ↦ 1) hc hwa hwb hlr h₁ hs₁
            | exact mulQuadratic_ok (fun _ ↦ 1) rfl hc hwa hwb hlr h₁ hs₁
        have hf : res.Shaped numVars := by
          first
            | exact addQuadratic_shaped hc hfa hfb h₁ hs₁
            | exact subQuadratic_shaped hc hfa hfb h₁ hs₁
            | exact mulQuadratic_shaped hc hfa hfb hlr h₁ hs₁
        have hm₂ : MemoShaped numVars { s₁ with memo := s₁.memo.insert ref res } :=
          memoShaped_insert numVars (fun ref f h ↦ hm ref f (kept.memo ▸ h)) hw hf
        obtain ⟨h₂, h₃, h₄⟩ := ih1 _ _ h hs' ⟨kept.clean.assumed, kept.clean.inverses⟩ hm₂
        exact ⟨h₂, h₃, h₄.trans kept.rows⟩
    · cases h

/-- The three sides of a row are shaped. -/
def _root_.Clap.ConstraintSystem.NormalQuadratic.Shaped (m : Nat) (r : NormalQuadratic p) : Prop :=
  ShapedCoeffs m r.A ∧ ShapedCoeffs m r.B ∧ ShapedCoeffs m r.C

/-- Lowering one assertion with no share site adds one shaped row. -/
theorem normalQuadratic_shaped {asn ref : Nat} {s s' : QuadraticSt p}
    (h : (normalQuadratic numVars σ asn ref).run s = .ok ((), s'))
    (hs' : s'.sites = #[]) (hc : Clean s) (hm : MemoShaped numVars s) :
    Clean s' ∧ MemoShaped numVars s' ∧ ∃ row, s'.rows = s.rows.push row ∧ row.Shaped numVars := by
  unfold normalQuadratic at h
  obtain ⟨x, s₁, h₁, h⟩ := run_bind_ok h
  cases run_modify_ok h
  unfold normalQuadratic₀ at h₁
  obtain ⟨_, s₀, h₀, h₁⟩ := run_bind_ok h₁
  obtain ⟨_, _, ⟨⟩, h₁⟩ := run_bind_ok h₁
  split at h₁
  · rename_i f hf
    obtain ⟨rfl, rfl⟩ := run_pure_ok h₁
    obtain ⟨hc₀, hm₀, hrows₀⟩ := loop_shaped numVars asn _ s _ h₀ hs' hc hm
    obtain ⟨-, hsh⟩ := hm₀ ref f hf
    refine ⟨⟨hc₀.assumed, hc₀.inverses⟩, fun r g h ↦ hm₀ r g h, _,
      congrArg (Array.push · _) hrows₀, ?_⟩
    rcases f with a | ⟨a, b, c⟩
    · exact ⟨ScaledCoeffs.shaped_toCoeffs hsh, shaped_constantCoeffs _ _, shaped_nil _⟩
    · exact ⟨ScaledCoeffs.shaped_toCoeffs hsh.1, ScaledCoeffs.shaped_toCoeffs hsh.2.1,
        ScaledCoeffs.shaped_toCoeffs hsh.2.2⟩
  · cases h₁

/-- Lowering the assertions with no share site keeps every row shaped. -/
theorem lowerAssertions_shaped (eq0s : Array ExprRef) (i : Nat) (st st' : QuadraticSt p)
    (h : lowerAssertions σ numVars eq0s i st = .ok st') (hs' : st'.sites = #[])
    (hc : Clean st) (hm : MemoShaped numVars st)
    (hr : ∀ (j : Nat) (row : NormalQuadratic p), st.rows[j]? = some row → row.Shaped numVars) :
    ∀ (j : Nat) (row : NormalQuadratic p), st'.rows[j]? = some row → row.Shaped numVars := by
  fun_induction lowerAssertions σ numVars eq0s i st
  case case1 j st hj st₁ hrun ih =>
    have hs₁ := lowerAssertions_mono numVars eq0s (j + 1) st₁ st' h hs'
    obtain ⟨hc₁, hm₁, row, hrows, hsh⟩ := normalQuadratic_shaped numVars hrun hs₁ hc hm
    refine ih h hc₁ hm₁ ?_
    intro k row' hk
    rw [hrows, Array.getElem?_push] at hk
    split at hk
    · cases hk
      exact hsh
    · exact hr k row' hk
  case case2 => cases h
  case case3 => cases h; exact hr

end Loop

end Clap.SoundComplete
