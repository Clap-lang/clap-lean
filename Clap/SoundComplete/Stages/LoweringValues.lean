import Clap.SoundComplete.Stages.LoweringShapes

/-! The lowering keeps the value and the shape of every node, so the row of each assertion is
shaped and holds exactly when the assertion is zero. -/

namespace Clap.SoundComplete

open ConstraintSystem Clap.Serialize HashConsM

variable {p : Nat} [Fact (Nat.Prime p)]

/-! ### Scaled linear forms -/

namespace ScaledCoeffs

open ConstraintSystem.ScaledCoeffs

/-- The value of a scaled linear form at the wire values `ρ`. -/
def _root_.Clap.ConstraintSystem.ScaledCoeffs.eval (ρ : Nat → ZMod p)
    (s : ScaledCoeffs p) : ZMod p :=
  evalCoeffs ρ s.toCoeffs

/-- The stored inverse is the factor's inverse. -/
def _root_.Clap.ConstraintSystem.ScaledCoeffs.WF (s : ScaledCoeffs p) : Prop :=
  ∀ k kinv, s.factor = some (k, kinv) → k * kinv = 1

/-- A scaled form is worth its terms, times its factor when it has one. -/
theorem eval_eq (ρ : Nat → ZMod p) (s : ScaledCoeffs p) :
    s.eval ρ = (match s.factor with
      | none => evalCoeffs ρ s.terms
      | some (k, _) => k * evalCoeffs ρ s.terms) := by
  rcases s with ⟨_ | ⟨k, kinv⟩, terms⟩ <;> simp [ScaledCoeffs.eval, toCoeffs, eval_scaleCoeffs]

/-- The scaled form of a list is worth the list. -/
@[simp] theorem eval_ofCoeffs (ρ : Nat → ZMod p) (a : Coefficients p) :
    (ofCoeffs a).eval ρ = evalCoeffs ρ a := rfl

/-- The scaled form of a list is well formed. -/
@[simp] theorem wf_ofCoeffs (a : Coefficients p) : (ofCoeffs a).WF := by
  simp [WF, ofCoeffs]

/-- Scaling by `k` multiplies the value by `k`. -/
theorem eval_smul (ρ : Nat → ZMod p) (k kinv : ZMod p) (s : ScaledCoeffs p) :
    (s.smul k kinv).eval ρ = k * s.eval ρ := by
  unfold smul
  split
  · rename_i hk
    simp [show k = 0 by simpa using hk, evalCoeffs]
  · rcases s with ⟨_ | ⟨a, ainv⟩, terms⟩ <;> simp [eval_eq, mul_assoc]

/-- Scaling by `k` with its inverse keeps a scaled form well formed. -/
theorem wf_smul {k kinv : ZMod p} (hk : k * kinv = 1) {s : ScaledCoeffs p} (hs : s.WF) :
    (s.smul k kinv).WF := by
  unfold smul
  split
  · simp
  · rcases s with ⟨_ | ⟨a, ainv⟩, terms⟩
    · simpa [WF] using hk
    · have ha := hs a ainv rfl
      simp only [WF, Option.some.injEq, Prod.mk.injEq, and_imp]
      rintro _ _ rfl rfl
      linear_combination k * kinv * ha + hk

/-- Negating a scaled form negates its value. -/
theorem eval_neg (ρ : Nat → ZMod p) (s : ScaledCoeffs p) : s.neg.eval ρ = -s.eval ρ := by
  simp [neg, eval_smul]

/-- Negating keeps a scaled form well formed. -/
theorem wf_neg {s : ScaledCoeffs p} (hs : s.WF) : s.neg.WF := wf_smul (by ring) hs

/-- Adding into a well formed scaled form adds the values. -/
theorem eval_addInto (ρ : Nat → ZMod p) {big : ScaledCoeffs p} (hb : big.WF)
    (small : ScaledCoeffs p) : (big.addInto small).eval ρ = big.eval ρ + small.eval ρ := by
  unfold addInto
  split
  · rename_i h
    rcases small with ⟨_ | ⟨k, kinv⟩, terms⟩ <;>
      simp_all [eval_eq, List.isEmpty_iff, evalCoeffs]
  · rcases big with ⟨_ | ⟨kb, binv⟩, bterms⟩ <;> rcases small with ⟨_ | ⟨k, kinv⟩, sterms⟩ <;>
      simp only [eval_eq, relativeTerms, eval_addCoeffsInto, eval_scaleCoeffs]
    · have h := hb kb binv rfl
      linear_combination evalCoeffs ρ sterms * h
    · have h := hb kb binv rfl
      linear_combination k * evalCoeffs ρ sterms * h

/-- Adding into a well formed scaled form keeps it well formed. -/
theorem wf_addInto {big : ScaledCoeffs p} (hb : big.WF) (small : ScaledCoeffs p) :
    (big.addInto small).WF := by
  unfold addInto
  split
  · exact hb
  · exact hb

/-- The sum of two well formed scaled forms is worth the sum of their values. -/
theorem eval_add (ρ : Nat → ZMod p) {a b : ScaledCoeffs p} (ha : a.WF) (hb : b.WF) :
    (a.add b).eval ρ = a.eval ρ + b.eval ρ := by
  unfold add
  split
  · exact eval_addInto ρ ha b
  · rw [eval_addInto ρ hb a, add_comm]

/-- The sum of two well formed scaled forms is well formed. -/
theorem wf_add {a b : ScaledCoeffs p} (ha : a.WF) (hb : b.WF) : (a.add b).WF := by
  unfold add
  split
  · exact wf_addInto ha b
  · exact wf_addInto hb a

/-- The difference of two well formed scaled forms is worth the difference of their values. -/
theorem eval_sub (ρ : Nat → ZMod p) {a b : ScaledCoeffs p} (ha : a.WF) (hb : b.WF) :
    (a.sub b).eval ρ = a.eval ρ - b.eval ρ := by
  simp [sub, eval_add ρ ha (wf_neg hb), eval_neg, sub_eq_add_neg]

/-- The difference of two well formed scaled forms is well formed. -/
theorem wf_sub {a b : ScaledCoeffs p} (ha : a.WF) (hb : b.WF) : (a.sub b).WF :=
  wf_add ha (wf_neg hb)

/-- A constant scaled form is worth its constant times the value of wire 0. -/
theorem eval_of_constantValue? (ρ : Nat → ZMod p) {s : ScaledCoeffs p} {v : ZMod p}
    (h : s.constantValue? = some v) : s.eval ρ = v * ρ 0 := by
  rcases s with ⟨_ | ⟨k, kinv⟩, terms⟩ <;> unfold constantValue? at h <;> split at h <;>
    simp_all [eval_eq, evalCoeffs] <;> subst h <;> ring

/-- Normalizing a scaled form keeps its value and gives a well formed one. -/
theorem normalized?_spec (ρ : Nat → ZMod p) {s s' : ScaledCoeffs p}
    (h : s.normalized? = some s') : s'.eval ρ = s.eval ρ ∧ s'.WF := by
  unfold normalized? at h
  rcases s with ⟨_ | ⟨k, kinv⟩, terms⟩ <;> simp at h
  subst h
  exact ⟨rfl, wf_ofCoeffs _⟩

end ScaledCoeffs

/-! ### Forms -/

/-- The value of a lowered node, a linear form or `A·B - C`. -/
def _root_.Clap.ConstraintSystem.Form.eval (ρ : Nat → ZMod p) : Form p → ZMod p
  | .inl a => a.eval ρ
  | .inr q => q.A.eval ρ * q.B.eval ρ - q.C.eval ρ

/-- Every scaled part of a form is well formed. -/
def _root_.Clap.ConstraintSystem.Form.WF : Form p → Prop
  | .inl a => a.WF
  | .inr q => q.A.WF ∧ q.B.WF ∧ q.C.WF

/-- No placeholder variables are assumed and every cached inverse is right. -/
structure Clean (s : QuadraticSt p) : Prop where
  assumed : ∀ r, r ∉ s.assumed
  inverses : ∀ (k v : ZMod p), s.inverses[k.val]? = some v → k ≠ 0 → k * v = 1

/-! ### Steps of the lowering monad -/

omit [Fact (Nat.Prime p)] in
/-- A bind that succeeds ran both of its steps with success. -/
theorem run_bind_ok {α β : Type} {x : QuadraticM p α} {f : α → QuadraticM p β}
    {s s' : QuadraticSt p} {b : β} (h : (x >>= f).run s = .ok (b, s')) :
    ∃ a s₁, x.run s = .ok (a, s₁) ∧ (f a).run s₁ = .ok (b, s') := by
  simp only [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; cases h
  | ok r => rw [hx] at h; exact ⟨r.1, r.2, rfl, h⟩

omit [Fact (Nat.Prime p)] in
/-- A `pure` returns its value and keeps the state. -/
theorem run_pure_ok {α : Type} {a b : α} {s s' : QuadraticSt p}
    (h : (pure a : QuadraticM p α).run s = .ok (b, s')) : b = a ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

omit [Fact (Nat.Prime p)] in
/-- Reporting a site changes only the sites, and they end empty only when they were empty and
nothing was reported. -/
theorem reportSite_ok {asn node : Nat} {op : BinaryOp} {ops : Array Nat} {s s' : QuadraticSt p}
    (h : (reportSite asn node op ops : QuadraticM p Unit).run s = .ok ((), s')) :
    s'.memo = s.memo ∧ s'.rows = s.rows ∧ s'.assumed = s.assumed ∧ s'.inverses = s.inverses ∧
      (s'.sites = #[] → s.sites = #[] ∧ ops = #[]) := by
  unfold reportSite at h
  split at h
  · cases h
    simp_all
  · cases h
    simp

/-- Assuming an operand shared keeps the sites. -/
theorem assumeShared_sites {n ref : Nat} {x : Form p} {a : ScaledCoeffs p} {s s' : QuadraticSt p}
    (h : (assumeShared n ref x).run s = .ok (a, s')) : s'.sites = s.sites := by
  unfold assumeShared at h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    split at h
    · cases h; rfl
    · obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
      cases h; rfl

/-- A linear operand is returned as it is, with the state unchanged. -/
theorem assumeShared_inl {n ref : Nat} {a b : ScaledCoeffs p} {s s' : QuadraticSt p}
    (h : (assumeShared n ref (.inl a)).run s = .ok (b, s')) : b = a ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

omit [Fact (Nat.Prime p)] in
/-- `shareLeft` reports a site unless an operand is already assumed shared. -/
theorem shareLeft_sites {asn node lr rr : Nat} {op : BinaryOp} {b : Bool} {s s' : QuadraticSt p}
    (h : (shareLeft asn node lr rr op).run s = .ok (b, s')) (hs : ∀ r, r ∉ s.assumed) :
    s'.sites ≠ #[] := by
  unfold shareLeft at h
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  simp only [Std.HashMap.contains_iff_mem, hs, ↓reduceIte] at h
  obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
  cases h
  intro he
  have := (reportSite_ok h₁).2.2.2.2 he
  simp only [Array.mk.injEq, reduceCtorEq, and_false] at this

/-- The inverse of a nonzero constant is right, and the lookup keeps the memo, the rows and a clean
state. -/
theorem inverseOf_ok {k v : ZMod p} {s s' : QuadraticSt p} (hk : k ≠ 0) (hc : Clean s)
    (h : (inverseOf k).run s = .ok (v, s')) :
    k * v = 1 ∧ s'.memo = s.memo ∧ s'.rows = s.rows ∧ Clean s' := by
  unfold inverseOf at h
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  split at h
  · rename_i hw
    cases h
    exact ⟨hc.inverses k _ hw hk, rfl, rfl, hc⟩
  · obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    cases h
    refine ⟨ZMod.mul_inv_of_unit k (Ne.isUnit hk), rfl, rfl, hc.assumed, ?_⟩
    intro k' w hw hk'
    rw [Std.HashMap.getElem?_insert] at hw
    split at hw
    · rename_i he
      have : k = k' := ZMod.val_injective p (by simpa using he)
      subst this
      cases hw
      exact ZMod.mul_inv_of_unit k (Ne.isUnit hk)
    · exact hc.inverses k' w hw hk'

/-- A step that kept the memo and the rows, and left the state clean. -/
structure Kept (s s' : QuadraticSt p) : Prop where
  memo : s'.memo = s.memo
  rows : s'.rows = s.rows
  clean : Clean s'

/-- The share branch of two quadratic operands always reports a site, so a run without sites
never takes it. -/
theorem quadratic_pair_sites {n asn node lr rr : Nat} {op : BinaryOp} {x y : Form p}
    {s s' : QuadraticSt p} {res : Form p} (hc : Clean s) (kl kr : ScaledCoeffs p → Form p)
    (h : (do
        if ← shareLeft asn node lr rr op then
          let l ← assumeShared n lr x
          return kl l
        else
          let l ← assumeShared n rr y
          return kr l : QuadraticM p (Form p)).run s = .ok (res, s')) :
    s'.sites ≠ #[] := by
  obtain ⟨b, s₁, h₁, h⟩ := run_bind_ok h
  have hs₁ := shareLeft_sites h₁ hc.assumed
  split at h <;>
  · obtain ⟨_, s₂, h₂, h⟩ := run_bind_ok h
    obtain ⟨rfl, rfl⟩ := run_pure_ok h
    rwa [assumeShared_sites h₂]

/-- Multiplying a well formed shaped form by `k` gives a well formed shaped form worth `k` times as
much, and keeps the state. -/
theorem mulByConstant_ok (ρ : Nat → ZMod p) {m : Nat} {k : ZMod p} {x res : Form p}
    {s s' : QuadraticSt p} (hc : Clean s) (hx : x.WF) (hxs : x.Shaped m)
    (h : (mulByConstant k x).run s = .ok (res, s')) :
    Kept s s' ∧ res.WF ∧ res.Shaped m ∧ res.eval ρ = k * x.eval ρ := by
  unfold mulByConstant at h
  split at h
  · rename_i hk
    obtain ⟨rfl, rfl⟩ := run_pure_ok h
    simp only [beq_iff_eq] at hk
    subst hk
    exact ⟨⟨rfl, rfl, hc⟩, ScaledCoeffs.wf_ofCoeffs _, shaped_nil m,
      by simp [Form.eval, evalCoeffs]⟩
  · rename_i hk
    simp only [beq_iff_eq] at hk
    obtain ⟨kinv, s₁, h₁, h⟩ := run_bind_ok h
    obtain ⟨hinv, hm, hr, hc₁⟩ := inverseOf_ok hk hc h₁
    have kept : Kept s s₁ := ⟨hm, hr, hc₁⟩
    rcases x with a | ⟨a, b, c⟩
    · obtain ⟨rfl, rfl⟩ := run_pure_ok h
      exact ⟨kept, ScaledCoeffs.wf_smul hinv hx, ScaledCoeffs.shaped_smul _ _ hxs,
        ScaledCoeffs.eval_smul ρ k kinv a⟩
    · obtain ⟨rfl, rfl⟩ := run_pure_ok h
      obtain ⟨ha, hb, hc'⟩ := hx
      refine ⟨kept, ⟨ScaledCoeffs.wf_smul hinv ha, hb, ScaledCoeffs.wf_smul hinv hc'⟩,
        ⟨ScaledCoeffs.shaped_smul _ _ hxs.1, hxs.2.1, ScaledCoeffs.shaped_smul _ _ hxs.2.2⟩, ?_⟩
      simp only [Form.eval, ScaledCoeffs.eval_smul]
      ring

/-- A sum that leaves no share site is well formed, shaped and worth the sum of its operands, and
keeps the state. -/
theorem addQuadratic_ok (ρ : Nat → ZMod p) {m n asn node lr rr : Nat} {x y res : Form p}
    {s s' : QuadraticSt p} (hc : Clean s) (hx : x.WF) (hy : y.WF) (hxs : x.Shaped m)
    (hys : y.Shaped m) (hlr : lr = rr → x = y)
    (h : (addQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    Kept s s' ∧ res.WF ∧ res.Shaped m ∧ res.eval ρ = x.eval ρ + y.eval ρ := by
  unfold addQuadratic at h
  rcases x with a | ⟨a, b, c⟩ <;> rcases y with l | ⟨a', b', c'⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨⟨rfl, rfl, hc⟩, ScaledCoeffs.wf_add hx hy, ScaledCoeffs.shaped_add hxs hys,
      ScaledCoeffs.eval_add ρ hx hy⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    obtain ⟨ha', hb', hc'⟩ := hy
    refine ⟨⟨rfl, rfl, hc⟩, ⟨ha', hb', ScaledCoeffs.wf_sub hc' hx⟩,
      ⟨hys.1, hys.2.1, ScaledCoeffs.shaped_sub hys.2.2 hxs⟩, ?_⟩
    simp only [Form.eval, ScaledCoeffs.eval_sub ρ hc' hx]
    ring
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    obtain ⟨ha, hb, hc''⟩ := hx
    refine ⟨⟨rfl, rfl, hc⟩, ⟨ha, hb, ScaledCoeffs.wf_sub hc'' hy⟩,
      ⟨hxs.1, hxs.2.1, ScaledCoeffs.shaped_sub hxs.2.2 hys⟩, ?_⟩
    simp only [Form.eval, ScaledCoeffs.eval_sub ρ hc'' hy]
    ring
  · dsimp only at h
    split at h
    · rename_i hl
      obtain ⟨kept, hw, hsh, he⟩ := mulByConstant_ok ρ hc hx hxs h
      refine ⟨kept, hw, hsh, ?_⟩
      rw [he, hlr (beq_iff_eq.mp hl)]
      ring
    · exact absurd hs' (quadratic_pair_sites hc _ _ h)

/-- A difference that leaves no share site is well formed, shaped and worth the difference of its
operands, and keeps the state. -/
theorem subQuadratic_ok (ρ : Nat → ZMod p) {m n asn node lr rr : Nat} {x y res : Form p}
    {s s' : QuadraticSt p} (hc : Clean s) (hx : x.WF) (hy : y.WF) (hxs : x.Shaped m)
    (hys : y.Shaped m) (hlr : lr = rr → x = y)
    (h : (subQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    Kept s s' ∧ res.WF ∧ res.Shaped m ∧ res.eval ρ = x.eval ρ - y.eval ρ := by
  unfold subQuadratic at h
  rcases x with a | ⟨a, b, c⟩ <;> rcases y with l | ⟨a', b', c'⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact ⟨⟨rfl, rfl, hc⟩, ScaledCoeffs.wf_sub hx hy, ScaledCoeffs.shaped_sub hxs hys,
      ScaledCoeffs.eval_sub ρ hx hy⟩
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    obtain ⟨ha', hb', hc'⟩ := hy
    refine ⟨⟨rfl, rfl, hc⟩,
      ⟨ScaledCoeffs.wf_neg ha', hb', ScaledCoeffs.wf_neg (ScaledCoeffs.wf_add hc' hx)⟩,
      ⟨ScaledCoeffs.shaped_neg hys.1, hys.2.1,
        ScaledCoeffs.shaped_neg (ScaledCoeffs.shaped_add hys.2.2 hxs)⟩, ?_⟩
    simp only [Form.eval, ScaledCoeffs.eval_neg, ScaledCoeffs.eval_add ρ hc' hx]
    ring
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    obtain ⟨ha, hb, hc''⟩ := hx
    refine ⟨⟨rfl, rfl, hc⟩, ⟨ha, hb, ScaledCoeffs.wf_add hc'' hy⟩,
      ⟨hxs.1, hxs.2.1, ScaledCoeffs.shaped_add hxs.2.2 hys⟩, ?_⟩
    simp only [Form.eval, ScaledCoeffs.eval_add ρ hc'' hy]
    ring
  · dsimp only at h
    split at h
    · rename_i hl
      obtain ⟨rfl, rfl⟩ := run_pure_ok h
      refine ⟨⟨rfl, rfl, hc⟩, ScaledCoeffs.wf_ofCoeffs _, shaped_nil m, ?_⟩
      rw [hlr (beq_iff_eq.mp hl), sub_self]
      rfl
    · exact absurd hs' (quadratic_pair_sites hc _ _ h)

/-- A product of two non-constant operands is rank-1 only when both are linear. -/
theorem mulTail_ok (ρ : Nat → ZMod p) {m n asn node lr rr : Nat} {x y res : Form p}
    {s s' : QuadraticSt p} (hc : Clean s) (hx : x.WF) (hy : y.WF) (hxs : x.Shaped m)
    (hys : y.Shaped m) (hlr : lr = rr → x = y)
    (h : (do
      let s ← get
      reportSite asn node BinaryOp.mul
          ((if (Sum.isRight x && !s.assumed.contains lr) = true then #[lr] else #[]) ++
            if (Sum.isRight y && !s.assumed.contains rr && rr != lr) = true then #[rr] else #[])
      let a ← assumeShared n lr x
      let b ← assumeShared n rr y
      pure (Sum.inr { A := a, B := b, C := ScaledCoeffs.ofCoeffs [] }) :
        QuadraticM p (Form p)).run s = .ok (res, s'))
    (hs' : s'.sites = #[]) :
    Kept s s' ∧ res.WF ∧ res.Shaped m ∧ res.eval ρ = x.eval ρ * y.eval ρ := by
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
  obtain ⟨a, s₂, h₂, h⟩ := run_bind_ok h
  obtain ⟨b, s₃, h₃, h⟩ := run_bind_ok h
  obtain ⟨rfl, rfl⟩ := run_pure_ok h
  obtain ⟨hm, hr, has, hi, hsites⟩ := reportSite_ok h₁
  have hs₁ : s₁.sites = #[] := by
    rw [← assumeShared_sites h₂, ← assumeShared_sites h₃]; exact hs'
  obtain ⟨-, hops⟩ := hsites hs₁
  have kept : Kept s s₁ :=
    ⟨hm, hr, ⟨fun r ↦ has ▸ hc.assumed r, fun k v hv ↦ hc.inverses k v (hi ▸ hv)⟩⟩
  have hnot : ∀ r, s.assumed.contains r = false := fun r ↦ by
    simpa [Std.HashMap.contains_iff_mem] using hc.assumed r
  simp only [hnot, Bool.not_false, Bool.and_true, Array.append_eq_empty_iff, ite_eq_right_iff]
    at hops
  obtain ⟨hxl, hyl⟩ := hops
  rcases x with a' | q
  · rcases y with b' | q'
    · obtain ⟨rfl, rfl⟩ := assumeShared_inl h₂
      obtain ⟨rfl, rfl⟩ := assumeShared_inl h₃
      exact ⟨kept, ⟨hx, hy, ScaledCoeffs.wf_ofCoeffs _⟩, ⟨hxs, hys, shaped_nil m⟩,
        by simp [Form.eval, evalCoeffs]⟩
    · simp at hyl
      exact absurd (hlr hyl.symm) (by simp)
  · simp at hxl

/-- A multiple by the constant of a constant linear form is worth its product with that form. -/
theorem constantFactor_ok (ρ : Nat → ZMod p) (hρ : ρ 0 = 1) {m : Nat} {a : ScaledCoeffs p}
    {k : ZMod p} (hk : a.constantValue? = some k) {y res : Form p} {s s' : QuadraticSt p}
    (hc : Clean s) (hy : y.WF) (hys : y.Shaped m)
    (h : (mulByConstant k y).run s = .ok (res, s')) :
    Kept s s' ∧ res.WF ∧ res.Shaped m ∧ res.eval ρ = Form.eval ρ (.inl a) * y.eval ρ := by
  obtain ⟨kept, hw, hsh, he⟩ := mulByConstant_ok ρ hc hy hys h
  refine ⟨kept, hw, hsh, ?_⟩
  rw [he]; simp only [Form.eval, ScaledCoeffs.eval_of_constantValue? ρ hk, hρ]; ring

/-- A product that leaves no share site is well formed, shaped and worth the product of its
operands, and keeps the state. -/
theorem mulQuadratic_ok (ρ : Nat → ZMod p) (hρ : ρ 0 = 1) {m n asn node lr rr : Nat}
    {x y res : Form p} {s s' : QuadraticSt p} (hc : Clean s) (hx : x.WF) (hy : y.WF)
    (hxs : x.Shaped m) (hys : y.Shaped m) (hlr : lr = rr → x = y)
    (h : (mulQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    Kept s s' ∧ res.WF ∧ res.Shaped m ∧ res.eval ρ = x.eval ρ * y.eval ρ := by
  unfold mulQuadratic at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | with_reducible exact mulTail_ok ρ hc hx hy hxs hys hlr h hs'
    | with_reducible exact constantFactor_ok ρ hρ ‹_› hc hy hys h
    | obtain ⟨kept, hw, hsh, he⟩ := constantFactor_ok ρ hρ ‹_› hc hx hxs h
      exact ⟨kept, hw, hsh, he.trans (mul_comm _ _)⟩

omit [Fact (Nat.Prime p)] in
/-- A `modify` that succeeds applies its function to the state. -/
theorem run_modify_ok {f : QuadraticSt p → QuadraticSt p} {s s' : QuadraticSt p} {u : PUnit}
    (h : (modify f : QuadraticM p PUnit).run s = .ok (u, s')) : s' = f s := by
  cases h; rfl

/-- Normalizing a well formed scaled form when possible keeps it well formed and keeps its value. -/
theorem normalizedGetD_spec (ρ : Nat → ZMod p) {s : ScaledCoeffs p} (hs : s.WF) :
    (s.normalized?.getD s).WF ∧ (s.normalized?.getD s).eval ρ = s.eval ρ := by
  cases h : s.normalized? with
  | none => exact ⟨hs, rfl⟩
  | some s' =>
    obtain ⟨he, hw⟩ := ScaledCoeffs.normalized?_spec ρ h
    exact ⟨hw, he⟩

/-- Normalizing a well formed form keeps it well formed and keeps its value. -/
theorem Form.normalized?_spec (ρ : Nat → ZMod p) {f f' : Form p} (hf : f.WF)
    (h : f.normalized? = some f') : f'.WF ∧ f'.eval ρ = f.eval ρ := by
  rcases f with a | ⟨a, b, c⟩
  · simp only [Form.normalized?, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    obtain ⟨he, hw⟩ := ScaledCoeffs.normalized?_spec ρ ha'
    exact ⟨hw, he⟩
  · simp only [Form.normalized?] at h
    split at h
    · cases h
    · cases h
      obtain ⟨ha, hb, hc⟩ := hf
      obtain ⟨ha', ea⟩ := normalizedGetD_spec ρ ha
      obtain ⟨hb', eb⟩ := normalizedGetD_spec ρ hb
      obtain ⟨hc', ec⟩ := normalizedGetD_spec ρ hc
      exact ⟨⟨ha', hb', hc'⟩, by simp only [Form.eval, ea, eb, ec]⟩

/-! ### Sites only grow -/

omit [Fact (Nat.Prime p)] in
/-- Looking up an inverse keeps the sites. -/
theorem inverseOf_sites {k v : ZMod p} {s s' : QuadraticSt p}
    (h : (inverseOf k).run s = .ok (v, s')) : s'.sites = s.sites := by
  unfold inverseOf at h
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    cases h; rfl

omit [Fact (Nat.Prime p)] in
/-- No sites after `shareLeft` means no sites before. -/
theorem shareLeft_mono {asn node lr rr : Nat} {op : BinaryOp} {b : Bool} {s s' : QuadraticSt p}
    (h : (shareLeft asn node lr rr op).run s = .ok (b, s')) (hs' : s'.sites = #[]) :
    s.sites = #[] := by
  unfold shareLeft at h
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  split at h
  · cases h; exact hs'
  · split at h
    · cases h; exact hs'
    · obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
      cases h
      exact ((reportSite_ok h₁).2.2.2.2 hs').1

/-- No sites after the share branch means no sites before. -/
theorem quadratic_pair_mono {n asn node lr rr : Nat} {op : BinaryOp} {x y : Form p}
    {s s' : QuadraticSt p} {res : Form p} (kl kr : ScaledCoeffs p → Form p)
    (h : (do
        if ← shareLeft asn node lr rr op then
          let l ← assumeShared n lr x
          return kl l
        else
          let l ← assumeShared n rr y
          return kr l : QuadraticM p (Form p)).run s = .ok (res, s'))
    (hs' : s'.sites = #[]) : s.sites = #[] := by
  obtain ⟨b, s₁, h₁, h⟩ := run_bind_ok h
  refine shareLeft_mono h₁ ?_
  split at h <;>
  · obtain ⟨_, s₂, h₂, h⟩ := run_bind_ok h
    obtain ⟨rfl, rfl⟩ := run_pure_ok h
    rwa [← assumeShared_sites h₂]

/-- No sites after a multiple by a constant means no sites before. -/
theorem mulByConstant_mono {k : ZMod p} {x res : Form p} {s s' : QuadraticSt p}
    (h : (mulByConstant k x).run s = .ok (res, s')) (hs' : s'.sites = #[]) : s.sites = #[] := by
  unfold mulByConstant at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h; exact hs'
  · obtain ⟨kinv, s₁, h₁, h⟩ := run_bind_ok h
    rw [← inverseOf_sites h₁]
    split at h <;> (obtain ⟨rfl, rfl⟩ := run_pure_ok h; exact hs')

/-- No sites after a sum means no sites before. -/
theorem addQuadratic_mono {n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (h : (addQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    s.sites = #[] := by
  unfold addQuadratic at h
  split at h
  any_goals (obtain ⟨rfl, rfl⟩ := run_pure_ok h; exact hs')
  split at h
  · exact mulByConstant_mono h hs'
  · exact quadratic_pair_mono _ _ h hs'

/-- No sites after a difference means no sites before. -/
theorem subQuadratic_mono {n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (h : (subQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    s.sites = #[] := by
  unfold subQuadratic at h
  split at h
  any_goals (obtain ⟨rfl, rfl⟩ := run_pure_ok h; exact hs')
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h
    exact hs'
  · exact quadratic_pair_mono _ _ h hs'

/-- No sites after the tail of a product means no sites before. -/
theorem mulTail_mono {n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (h : (do
      let s ← get
      reportSite asn node BinaryOp.mul
          ((if (Sum.isRight x && !s.assumed.contains lr) = true then #[lr] else #[]) ++
            if (Sum.isRight y && !s.assumed.contains rr && rr != lr) = true then #[rr] else #[])
      let a ← assumeShared n lr x
      let b ← assumeShared n rr y
      pure (Sum.inr { A := a, B := b, C := ScaledCoeffs.ofCoeffs [] }) :
        QuadraticM p (Form p)).run s = .ok (res, s'))
    (hs' : s'.sites = #[]) : s.sites = #[] := by
  obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
  obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
  obtain ⟨a, s₂, h₂, h⟩ := run_bind_ok h
  obtain ⟨b, s₃, h₃, h⟩ := run_bind_ok h
  obtain ⟨rfl, rfl⟩ := run_pure_ok h
  exact ((reportSite_ok h₁).2.2.2.2
    (by rw [← assumeShared_sites h₂, ← assumeShared_sites h₃]; exact hs')).1

/-- No sites after a product means no sites before. -/
theorem mulQuadratic_mono {n asn node lr rr : Nat} {x y res : Form p} {s s' : QuadraticSt p}
    (h : (mulQuadratic n asn node lr rr x y).run s = .ok (res, s')) (hs' : s'.sites = #[]) :
    s.sites = #[] := by
  unfold mulQuadratic at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact mulByConstant_mono h hs'
    | exact mulTail_mono h hs'

/-! ### The traversal -/

section Loop

variable (σ : HashConsSt p) (numVars : Nat) (Γ : VarStore p) (ρ : Nat → ZMod p)

/-- Every memo entry is shaped and is the value of its node. -/
def MemoOK (s : QuadraticSt p) : Prop :=
  ∀ ref f, s.memo[ref]? = some f →
    f.WF ∧ f.Shaped numVars ∧ Expr.evalRec Γ ⦃ref, σ⦄ = some (f.eval ρ)

/-- Every pending `finish` frame is the node it names. -/
def FramesOK (frames : List QuadraticFrame) : Prop :=
  ∀ ref l r op, QuadraticFrame.finish ref l r op ∈ frames → σ[ref]? = some (.binary_op l r op)

/-- Row `j` is the shaped row of assertion `j`. -/
def RowsOK (eq0s : Array ExprRef) (rows : Array (NormalQuadratic p)) : Prop :=
  ∀ (j : Nat) (row : NormalQuadratic p), rows[j]? = some row → row.Shaped numVars ∧
    ∃ ref v, eq0s[j]? = some ref ∧ Expr.evalRec Γ ⦃ref, σ⦄ = some v ∧
      (evalCoeffs ρ row.A * evalCoeffs ρ row.B = evalCoeffs ρ row.C ↔ v = 0)

variable {σ numVars Γ ρ}

/-- Inserting a well formed shaped form with the value of its node keeps `MemoOK`. -/
theorem memoOK_insert {s : QuadraticSt p} (hm : MemoOK σ numVars Γ ρ s) {ref : Nat} {f : Form p}
    (hf : f.WF) (hsh : f.Shaped numVars) (he : Expr.evalRec Γ ⦃ref, σ⦄ = some (f.eval ρ)) :
    MemoOK σ numVars Γ ρ { s with memo := s.memo.insert ref f } := by
  intro ref' f' h
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at h
  split at h
  · rename_i hr
    subst hr
    cases h
    exact ⟨hf, hsh, he⟩
  · exact hm ref' f' h

/-- `MemoOK` reads only the memo. -/
theorem memoOK_of_memo {s s' : QuadraticSt p} (hm : MemoOK σ numVars Γ ρ s)
    (he : s'.memo = s.memo) : MemoOK σ numVars Γ ρ s' := by
  intro ref f h
  rw [he] at h
  exact hm ref f h

omit [Fact (Nat.Prime p)] in
/-- Dropping the top frame keeps every pending frame the node it names. -/
theorem framesOK_tail {f : QuadraticFrame} {rest : List QuadraticFrame}
    (hf : FramesOK σ (f :: rest)) : FramesOK σ rest :=
  fun ref l r op h ↦ hf ref l r op (List.mem_cons_of_mem _ h)

omit [Fact (Nat.Prime p)] in
/-- The heap entry at `ref` is the dereference of `ref`. -/
theorem deref_of_getElem? {ref : Nat} {e : CacheExpr p} (h : σ[ref]? = some e) :
    Expr.deref ⦃ref, σ⦄ = some e := by
  rw [getElem?_eq] at h
  exact h

variable (numVars)

/-- No sites after the traversal means no sites before. -/
theorem loop_mono (assertion : Nat) (frames : List QuadraticFrame) (s s' : QuadraticSt p)
    (h : (normalQuadraticLoop σ numVars assertion frames).run s = .ok ((), s'))
    (hs' : s'.sites = #[]) : s.sites = #[] := by
  fun_induction normalQuadraticLoop σ numVars assertion frames generalizing s s'
  case case1 =>
    obtain ⟨-, rfl⟩ := run_pure_ok h
    exact hs'
  case case2 ref rest ih2 ih1 =>
    obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    split at h
    · dsimp only at h
      split at h
      · obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
        cases run_modify_ok h₁
        have := ih2 _ _ h hs'
        exact this
      · exact ih2 _ _ h hs'
    · split at h
      · cases h
      · obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
        cases run_modify_ok h₁
        have := ih2 _ _ h hs'
        exact this
      · split at h
        · obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
          cases run_modify_ok h₁
          have := ih2 _ _ h hs'
          exact this
        · cases h
      · rename_i l r op hop
        exact ih1 l r op hop _ _ h hs'
  case case3 ref l r op rest ih1 =>
    obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    split at h
    · dsimp only at h
      split at h <;>
      · obtain ⟨res, s₁, h₁, h⟩ := run_bind_ok h
        obtain ⟨_, s₂, h₂, h⟩ := run_bind_ok h
        cases run_modify_ok h₂
        have hs₂ := ih1 _ _ h hs'
        have hs₁ : s₁.sites = #[] := hs₂
        first
          | exact addQuadratic_mono h₁ hs₁
          | exact subQuadratic_mono h₁ hs₁
          | exact mulQuadratic_mono h₁ hs₁
    · cases h

/-- A traversal that leaves no share site keeps the state clean and `MemoOK`, and adds no row. -/
theorem loop_ok (hρ : ρ 0 = 1) (hΓ : ∀ i < numVars, Γ[i]? = some (ρ (i + 1))) (assertion : Nat)
    (frames : List QuadraticFrame) (s s' : QuadraticSt p)
    (h : (normalQuadraticLoop σ numVars assertion frames).run s = .ok ((), s'))
    (hs' : s'.sites = #[]) (hc : Clean s) (hm : MemoOK σ numVars Γ ρ s) (hf : FramesOK σ frames) :
    Clean s' ∧ MemoOK σ numVars Γ ρ s' ∧ s'.rows = s.rows := by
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
        obtain ⟨hw, hsh, he⟩ := hm ref form hform
        obtain ⟨hw', he'⟩ := Form.normalized?_spec ρ hw hform'
        have hm₁ : MemoOK σ numVars Γ ρ { s with memo := s.memo.insert ref form' } :=
          memoOK_insert hm hw' (Form.shaped_normalized? hsh hform') (by rw [he, he'])
        obtain ⟨h₂, h₃, h₄⟩ := ih2 _ _ h hs' ⟨hc.assumed, hc.inverses⟩ hm₁ (framesOK_tail hf)
        exact ⟨h₂, h₃, h₄⟩
      · exact ih2 _ _ h hs' hc hm (framesOK_tail hf)
    · split at h
      · cases h
      · rename_i k hk
        obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
        cases run_modify_ok h₁
        have hm₁ : MemoOK σ numVars Γ ρ
            { s with memo := s.memo.insert ref (.inl (.ofCoeffs (constantCoeffs k))) } := by
          refine memoOK_insert hm (ScaledCoeffs.wf_ofCoeffs _) (shaped_constantCoeffs numVars k) ?_
          rw [Clap.evalRec_c (deref_of_getElem? hk)]
          simp only [Form.eval, ScaledCoeffs.eval_ofCoeffs, constantCoeffs, eval_insertCoeff, hρ]
          simp [evalCoeffs]
        obtain ⟨h₂, h₃, h₄⟩ := ih2 _ _ h hs' ⟨hc.assumed, hc.inverses⟩ hm₁ (framesOK_tail hf)
        exact ⟨h₂, h₃, h₄⟩
      · rename_i i hi
        split at h
        · rename_i hlt
          obtain ⟨_, s₁, h₁, h⟩ := run_bind_ok h
          cases run_modify_ok h₁
          have hm₁ : MemoOK σ numVars Γ ρ
              { s with memo := s.memo.insert ref (.inl (.ofCoeffs (variableCoeffs i))) } := by
            refine memoOK_insert hm (ScaledCoeffs.wf_ofCoeffs _) (shaped_variableCoeffs hlt) ?_
            rw [Clap.evalRec_v (deref_of_getElem? hi), hΓ i hlt]
            simp [Form.eval, variableCoeffs, evalCoeffs]
          obtain ⟨h₂, h₃, h₄⟩ := ih2 _ _ h hs' ⟨hc.assumed, hc.inverses⟩ hm₁ (framesOK_tail hf)
          exact ⟨h₂, h₃, h₄⟩
        · cases h
      · rename_i l r op hop
        refine ih1 l r op hop _ _ h hs' hc hm ?_
        intro ref' l' r' op' hmem
        simp only [List.mem_cons, reduceCtorEq, QuadraticFrame.finish.injEq, false_or] at hmem
        rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | hmem
        · exact hop
        · exact framesOK_tail hf ref' l' r' op' hmem
  case case3 ref l r op rest ih1 =>
    obtain ⟨_, _, ⟨⟩, h⟩ := run_bind_ok h
    split at h
    · rename_i a b ha hb
      dsimp only at h
      have hd := deref_of_getElem? (hf ref l r op List.mem_cons_self)
      obtain ⟨hwa, hsa, hea⟩ := hm l a ha
      obtain ⟨hwb, hsb, heb⟩ := hm r b hb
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
        obtain ⟨kept, hw, hsh, he⟩ : Kept s s₁ ∧ res.WF ∧ res.Shaped numVars ∧ _ := by
          first
            | exact addQuadratic_ok ρ hc hwa hwb hsa hsb hlr h₁ hs₁
            | exact subQuadratic_ok ρ hc hwa hwb hsa hsb hlr h₁ hs₁
            | exact mulQuadratic_ok ρ hρ hc hwa hwb hsa hsb hlr h₁ hs₁
        have hm₂ : MemoOK σ numVars Γ ρ { s₁ with memo := s₁.memo.insert ref res } := by
          refine memoOK_insert (memoOK_of_memo hm kept.memo) hw hsh ?_
          rw [evalRec_binOp hd]
          simp only at hea heb ⊢
          rw [hea, heb, he]
          rfl
        obtain ⟨h₂, h₃, h₄⟩ := ih1 _ _ h hs' ⟨kept.clean.assumed, kept.clean.inverses⟩ hm₂
          (framesOK_tail hf)
        exact ⟨h₂, h₃, h₄.trans kept.rows⟩
    · cases h

/-- The row of a well formed form holds exactly when the form is worth zero. -/
theorem row_holds_iff (hρ : ρ 0 = 1) {f : Form p} (hw : f.WF) :
    let row := match f.toNormal with
      | .inl a => NormalQuadratic.mk a (constantCoeffs 1) []
      | .inr q => q
    evalCoeffs ρ row.A * evalCoeffs ρ row.B = evalCoeffs ρ row.C ↔ f.eval ρ = 0 := by
  rcases f with a | ⟨a, b, c⟩
  · simp [Form.toNormal, Form.eval, ScaledCoeffs.eval, constantCoeffs,
      eval_insertCoeff, hρ, evalCoeffs]
  · simp [Form.toNormal, Form.eval, ScaledCoeffs.eval, sub_eq_zero]

/-- One assertion adds one shaped row, which holds exactly when the assertion's node is zero. -/
theorem normalQuadratic_ok (hρ : ρ 0 = 1) (hΓ : ∀ i < numVars, Γ[i]? = some (ρ (i + 1)))
    {asn ref : Nat} {s s' : QuadraticSt p}
    (h : (normalQuadratic numVars σ asn ref).run s = .ok ((), s'))
    (hs' : s'.sites = #[]) (hc : Clean s) (hm : MemoOK σ numVars Γ ρ s) :
    Clean s' ∧ MemoOK σ numVars Γ ρ s' ∧ ∃ row v, s'.rows = s.rows.push row ∧
      row.Shaped numVars ∧ Expr.evalRec Γ ⦃ref, σ⦄ = some v ∧
        (evalCoeffs ρ row.A * evalCoeffs ρ row.B = evalCoeffs ρ row.C ↔ v = 0) := by
  unfold normalQuadratic at h
  obtain ⟨x, s₁, h₁, h⟩ := run_bind_ok h
  cases run_modify_ok h
  unfold normalQuadratic₀ at h₁
  obtain ⟨_, s₀, h₀, h₁⟩ := run_bind_ok h₁
  obtain ⟨_, _, ⟨⟩, h₁⟩ := run_bind_ok h₁
  split at h₁
  · rename_i f hf
    obtain ⟨rfl, rfl⟩ := run_pure_ok h₁
    have hframes : FramesOK σ [QuadraticFrame.visit ref] := by
      intro _ _ _ _ hmem
      simp at hmem
    obtain ⟨hc₀, hm₀, hrows₀⟩ := loop_ok numVars hρ hΓ asn _ s _ h₀ hs' hc hm hframes
    obtain ⟨hw, hsh, he⟩ := hm₀ ref f hf
    refine ⟨⟨hc₀.assumed, hc₀.inverses⟩, memoOK_of_memo hm₀ rfl, _, _,
      congrArg (Array.push · _) hrows₀, ?_, he, row_holds_iff hρ hw⟩
    rcases f with a | ⟨a, b, c⟩
    · exact ⟨ScaledCoeffs.shaped_toCoeffs hsh, shaped_constantCoeffs _ _, shaped_nil _⟩
    · exact ⟨ScaledCoeffs.shaped_toCoeffs hsh.1, ScaledCoeffs.shaped_toCoeffs hsh.2.1,
        ScaledCoeffs.shaped_toCoeffs hsh.2.2⟩
  · cases h₁

/-- No sites after lowering one assertion means no sites before. -/
theorem normalQuadratic_mono {asn ref : Nat} {s s' : QuadraticSt p}
    (h : (normalQuadratic numVars σ asn ref).run s = .ok ((), s')) (hs' : s'.sites = #[]) :
    s.sites = #[] := by
  unfold normalQuadratic at h
  obtain ⟨x, s₁, h₁, h⟩ := run_bind_ok h
  cases run_modify_ok h
  unfold normalQuadratic₀ at h₁
  obtain ⟨_, s₀, h₀, h₁⟩ := run_bind_ok h₁
  obtain ⟨_, _, ⟨⟩, h₁⟩ := run_bind_ok h₁
  split at h₁
  · obtain ⟨rfl, rfl⟩ := run_pure_ok h₁
    exact loop_mono numVars asn _ s _ h₀ hs'
  · cases h₁

/-- No sites after lowering the assertions means no sites before. -/
theorem lowerAssertions_mono (eq0s : Array ExprRef) (i : Nat) (st st' : QuadraticSt p)
    (h : lowerAssertions σ numVars eq0s i st = .ok st') (hs' : st'.sites = #[]) :
    st.sites = #[] := by
  fun_induction lowerAssertions σ numVars eq0s i st
  case case1 j st hj st₁ hrun ih =>
    exact normalQuadratic_mono numVars hrun (ih h)
  case case2 => cases h
  case case3 => cases h; exact hs'

/-- Lowering the assertions from `i` with no share site gives one row per assertion and keeps
`RowsOK`. -/
theorem lowerAssertions_ok (hρ : ρ 0 = 1) (hΓ : ∀ i < numVars, Γ[i]? = some (ρ (i + 1)))
    (eq0s : Array ExprRef) (i : Nat) (st st' : QuadraticSt p)
    (h : lowerAssertions σ numVars eq0s i st = .ok st') (hs' : st'.sites = #[])
    (hc : Clean st) (hm : MemoOK σ numVars Γ ρ st) (hi : st.rows.size = i)
    (hr : RowsOK σ numVars Γ ρ eq0s st.rows) (hle : i ≤ eq0s.size) :
    st'.rows.size = eq0s.size ∧ RowsOK σ numVars Γ ρ eq0s st'.rows := by
  fun_induction lowerAssertions σ numVars eq0s i st
  case case1 j st hj st₁ hrun ih =>
    have hs₁ := lowerAssertions_mono numVars eq0s (j + 1) st₁ st' h hs'
    obtain ⟨hc₁, hm₁, row, v, hrows, hsh, hv, hholds⟩ :=
      normalQuadratic_ok numVars hρ hΓ hrun hs₁ hc hm
    refine ih h hc₁ hm₁ (by simp [hrows, hi]) ?_ (by omega)
    intro k row' hk
    rw [hrows, Array.getElem?_push] at hk
    split at hk
    · rename_i hkj
      cases hk
      refine ⟨hsh, eq0s[j], v, ?_, hv, hholds⟩
      rw [hkj, hi]
      simp [hj]
    · exact hr k row' hk
  case case2 => cases h
  case case3 j st hj =>
    cases h
    exact ⟨by omega, hr⟩

end Loop

/-! ### The whole lowering -/

/-- The empty lowering state is clean. -/
theorem clean_empty : Clean ({} : QuadraticSt p) :=
  ⟨fun r ↦ Std.HashMap.not_mem_empty, fun k v h ↦ by simp at h⟩

/-- `checked32 n` gives `x` exactly when `n` fits 32 bits and `x` is `n`. -/
theorem checked32_eq_ok {n : ℕ} {x : UInt32} :
    checked32 n = .ok x ↔ n < UInt32.size ∧ UInt32.ofNat n = x := by
  unfold checked32
  split <;> simp only [Except.ok.injEq, reduceCtorEq, true_and, false_and, *]

/-- A `lowerRows` that succeeds checked its counts and lowered every assertion with no share
site. -/
theorem lowerRows_ok {cs : ConstraintSystem p} {nPub nPrv numVars : ℕ}
    {rows : Array (NormalQuadratic p)} (h : lowerRows cs nPub nPrv numVars = .ok rows) :
    nPub + nPrv ≤ numVars ∧ numVars + 1 < UInt32.size ∧ rows.size < UInt32.size ∧
      fieldSizeFor p < UInt32.size ∧
      ∃ st, lowerAssertions cs.σ numVars cs.eq0s 0 {} = .ok st ∧ st.sites = #[] ∧
        st.rows = rows := by
  unfold lowerRows at h
  dsimp only at h
  split at h
  · obtain ⟨_, h1, -⟩ := except_bind_eq_ok.mp h
    exact nomatch h1
  rename_i hin
  obtain ⟨_, h2, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨st, hst, h⟩ := except_bind_eq_ok.mp h
  split at h
  · rename_i hsites
    obtain ⟨_, hc, h⟩ := except_bind_eq_ok.mp h
    cases h
    unfold checkSizes at hc
    obtain ⟨_, hR, hc⟩ := except_bind_eq_ok.mp hc
    obtain ⟨_, hF, -⟩ := except_bind_eq_ok.mp hc
    exact ⟨by omega, (checked32_eq_ok.mp h2).1, (checked32_eq_ok.mp hR).1,
      (checked32_eq_ok.mp hF).1, st, hst, by simpa only [Array.isEmpty_iff] using hsites, rfl⟩
  · obtain ⟨_, h3, -⟩ := except_bind_eq_ok.mp h
    exact nomatch h3

end Clap.SoundComplete
