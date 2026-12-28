import Clap.SoundComplete.Stages.RowsPass
import Clap.SoundComplete.Stages.Poly4
import Clap.Compiler.Opt.InlineRows

/-! Post-lowering `inline` soundness, completeness and well-formedness on rows. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-! ### Boolean certificates -/

/-- When `w 0 = 1`, a row holds exactly when its `Poly4` evaluates to zero. -/
theorem holds_iff_eval_ofQuadratic_eq_zero [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (q : NormalQuadratic p) :
    q.Holds w ↔ Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) = 0 := by
  rw [NormalQuadratic.Holds, eval_poly4_ofQuadratic h0, sub_eq_zero]

/-- `rowAllowed` returns only a non-excluded in-bounds row. -/
private theorem rowAllowed_some {rows : Array (NormalQuadratic p)} {excluded : Array Bool}
    {r : ℕ} {q : NormalQuadratic p}
    (h : Opt.Inline.rowAllowed rows excluded r = some q) :
    r < rows.size ∧ excluded[r]?.getD false = false ∧ rows[r]? = some q := by
  unfold Opt.Inline.rowAllowed at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    exact ⟨hc.1, hc.2, h⟩
  · cases h

/-- Every recorded pair in `excl` has zero product on `w`. -/
def ExclPairsSound [Fact p.Prime] (w : ℕ → ZMod p) (excl : Opt.Inline.ExclPairs) : Prop :=
  ∀ pr, excl.contains pr = true → w pr.1 * w pr.2 = 0

/-- Querying a sound `ExclPairs` set yields a zero product. -/
theorem hasExclPair_sound [Fact p.Prime] {w : ℕ → ZMod p} {excl : Opt.Inline.ExclPairs}
    (hex : ExclPairsSound w excl) {u v : ℕ} (h : Opt.Inline.hasExclPair excl u v = true) :
    w u * w v = 0 := by
  unfold Opt.Inline.hasExclPair at h
  simp only [Bool.and_eq_true] at h
  have hpr := hex (Opt.Inline.normPair u v) h.2
  unfold Opt.Inline.normPair at hpr
  split at hpr
  · exact hpr
  · rw [mul_comm]; exact hpr

/-- Inserting a proved zero-product pair preserves `ExclPairsSound`. -/
theorem insertExclPair_sound [Fact p.Prime] {w : ℕ → ZMod p} {excl : Opt.Inline.ExclPairs}
    {u v : ℕ} (hex : ExclPairsSound w excl) (huv : w u * w v = 0) :
    ExclPairsSound w (Opt.Inline.insertExclPair excl u v) := by
  unfold Opt.Inline.insertExclPair
  split
  · exact hex
  · intro pr hpr
    rw [Std.HashSet.contains_insert] at hpr
    rcases Bool.or_eq_true_iff.mp hpr with heq | hold
    · have hpeq : Opt.Inline.normPair u v = pr := beq_iff_eq.mp heq
      rw [← hpeq]
      unfold Opt.Inline.normPair
      split
      · exact huv
      · rw [mul_comm]; exact huv
    · exact hex pr hold

/-- One validated `FactStep` produces a sound boolean or mutual-exclusion fact on `w`. -/
theorem checkFactStep_sound [Fact p.Prime] {numWires : ℕ} {rows : Array (NormalQuadratic p)}
    {excluded isBool : Array Bool} {excl : Opt.Inline.ExclPairs} {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (hrows : ∀ r q, r < rows.size → excluded[r]?.getD false = false → rows[r]? = some q → q.Holds w)
    (hprevB : ∀ b, isBool[b]?.getD false = true → w b * w b = w b)
    (hprevE : ExclPairsSound w excl)
    {step : Opt.Inline.FactStep p} {out : Opt.Inline.VerifiedFact}
    (hstep : Opt.Inline.checkFactStep numWires rows excluded isBool excl step = some out) :
    match out with
    | .bool b => w b * w b = w b
    | .excl u v => w u * w v = 0 := by
  have heFn : ∀ u v, Opt.Inline.hasExclPair excl u v = true → w u * w v = 0 :=
    fun _ _ h ↦ hasExclPair_sound hprevE h
  cases step with
  | bitRow r bw =>
    unfold Opt.Inline.checkFactStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i hlt
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        not_lt, not_or, not_le] at hlt
      cases hr : Opt.Inline.rowAllowed rows excluded r with
      | none => rw [hr] at hstep; cases hstep
      | some q =>
        rw [hr] at hstep
        dsimp only at hstep
        split at hstep
        · rename_i hc
          obtain rfl := Option.some.inj hstep
          obtain ⟨hrlt, hex, hget⟩ := rowAllowed_some hr
          have hf0 := (holds_iff_eval_ofQuadratic_eq_zero h0 q).mp (hrows r q hrlt hex hget)
          simp only [Bool.and_eq_true] at hc
          exact bitRow_bool hlt.1 hc.1 hc.2 hf0
        · cases hstep
  | isZeroPair r1 r2 o =>
    unfold Opt.Inline.checkFactStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i hlt
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        not_lt, not_or, not_le] at hlt
      cases hr1 : Opt.Inline.rowAllowed rows excluded r1 with
      | none => rw [hr1] at hstep; cases hstep
      | some q1 =>
        cases hr2 : Opt.Inline.rowAllowed rows excluded r2 with
        | none => rw [hr1, hr2] at hstep; cases hstep
        | some q2 =>
          rw [hr1, hr2] at hstep
          dsimp only at hstep
          cases hw : Opt.Inline.extractIsZeroWitness q1 q2 o with
          | none => rw [hw] at hstep; cases hstep
          | some wit =>
            obtain ⟨A, E, k1, k2⟩ := wit
            rw [hw] at hstep
            dsimp only at hstep
            split at hstep
            · rename_i hc
              obtain rfl := Option.some.inj hstep
              obtain ⟨h1lt, h1ex, h1get⟩ := rowAllowed_some hr1
              obtain ⟨h2lt, h2ex, h2get⟩ := rowAllowed_some hr2
              have hf1 := (holds_iff_eval_ofQuadratic_eq_zero h0 q1).mp (hrows r1 q1 h1lt h1ex h1get)
              have hf2 := (holds_iff_eval_ofQuadratic_eq_zero h0 q2).mp (hrows r2 q2 h2lt h2ex h2get)
              simp only [Bool.and_eq_true] at hc
              exact isZeroPair_bool hlt.1 hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 hf1 hf2
            · cases hstep
  | derived r y P =>
    unfold Opt.Inline.checkFactStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i hlt
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        not_lt, not_or, not_le] at hlt
      cases hr : Opt.Inline.rowAllowed rows excluded r with
      | none => rw [hr] at hstep; cases hstep
      | some q =>
        rw [hr] at hstep
        dsimp only at hstep
        split at hstep
        · rename_i hc
          obtain rfl := Option.some.inj hstep
          obtain ⟨hrlt, hex, hget⟩ := rowAllowed_some hr
          have hf0 := (holds_iff_eval_ofQuadratic_eq_zero h0 q).mp (hrows r q hrlt hex hget)
          simp only [Bool.and_eq_true] at hc
          exact derived_bool_env hprevB heFn hlt.1.1 hc.1.1 hc.1.2 hc.2 hf0
        · cases hstep
  | zeroProd r u v =>
    unfold Opt.Inline.checkFactStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i hlt
      have hu : 0 < u ∧ 0 < v := by
        cases h1 : decide (0 < u) <;> cases h2 : decide (0 < v) <;> simp [h1, h2] at hlt
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      cases hr : Opt.Inline.rowAllowed rows excluded r with
      | none => rw [hr] at hstep; cases hstep
      | some q =>
        rw [hr] at hstep
        dsimp only at hstep
        split at hstep
        · cases hstep
        · generalize (if u ≤ v then [u, v] else [v, u]) = m at hstep
          split at hstep
          · rename_i hc
            obtain rfl := Option.some.inj hstep
            obtain ⟨hrlt, hex, hget⟩ := rowAllowed_some hr
            have hf0 := (holds_iff_eval_ofQuadratic_eq_zero h0 q).mp (hrows r q hrlt hex hget)
            simp only [Bool.and_eq_true] at hc
            exact zeroProd_excl hu.1 hu.2 hc.1 hc.2 hf0
          · cases hstep
  | offsetExcl r1 r2 u v =>
    unfold Opt.Inline.checkFactStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i hlt
      have huv : 0 < u ∧ 0 < v := by
        cases h1 : decide (0 < u) <;> cases h2 : decide (0 < v) <;> simp [h1, h2] at hlt
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      cases hr1 : Opt.Inline.rowAllowed rows excluded r1 with
      | none => rw [hr1] at hstep; cases hstep
      | some q1 =>
        cases hr2 : Opt.Inline.rowAllowed rows excluded r2 with
        | none => rw [hr1, hr2] at hstep; cases hstep
        | some q2 =>
          rw [hr1, hr2] at hstep
          dsimp only at hstep
          split at hstep
          · cases hstep
          · cases hw : Opt.Inline.extractOffsetExclWitness q1 q2 u v with
            | none => rw [hw] at hstep; cases hstep
            | some wit =>
              obtain ⟨E, δ1, δ2, k1, k2⟩ := wit
              rw [hw] at hstep
              dsimp only at hstep
              split at hstep
              · rename_i hc
                obtain rfl := Option.some.inj hstep
                obtain ⟨h1lt, h1ex, h1get⟩ := rowAllowed_some hr1
                obtain ⟨h2lt, h2ex, h2get⟩ := rowAllowed_some hr2
                have hf1 := (holds_iff_eval_ofQuadratic_eq_zero h0 q1).mp (hrows r1 q1 h1lt h1ex h1get)
                have hf2 := (holds_iff_eval_ofQuadratic_eq_zero h0 q2).mp (hrows r2 q2 h2lt h2ex h2get)
                simp only [Bool.and_eq_true] at hc
                have hz1 := offsetFactor_zero huv.1 hc.1.1.1.1.1 hc.1.2 hf1
                have hz2 := offsetFactor_zero huv.2 hc.1.1.1.1.2 hc.2 hf2
                exact offsetPair_excl hz1 hz2 hc.1.1.1.2
              · cases hstep
  | derivedExcl r y v P =>
    unfold Opt.Inline.checkFactStep at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i hlt
      have hyv : 0 < y ∧ 0 < v := by
        cases h1 : decide (0 < y) <;> cases h2 : decide (0 < v) <;> simp [h1, h2] at hlt
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      cases hr : Opt.Inline.rowAllowed rows excluded r with
      | none => rw [hr] at hstep; cases hstep
      | some q =>
        rw [hr] at hstep
        dsimp only at hstep
        split at hstep
        · cases hstep
        · split at hstep
          · rename_i hc
            obtain rfl := Option.some.inj hstep
            obtain ⟨hrlt, hex, hget⟩ := rowAllowed_some hr
            have hf0 := (holds_iff_eval_ofQuadratic_eq_zero h0 q).mp (hrows r q hrlt hex hget)
            simp only [Bool.and_eq_true] at hc
            exact derived_excl hprevB heFn hyv.1 hyv.2 hc.1.1 hc.1.2 hc.2 hf0
          · cases hstep

/-- Every fact produced by `evalFactCert` holds whenever all non-excluded rows hold on `w`. -/
theorem evalFactCert_sound [Fact p.Prime] {numWires : ℕ} {rows : Array (NormalQuadratic p)}
    {excluded : Array Bool} {cert : Opt.Inline.FactCert p} {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (hrows : ∀ r q, r < rows.size → excluded[r]?.getD false = false → rows[r]? = some q → q.Holds w) :
    let res := Opt.Inline.evalFactCert numWires rows excluded cert
    (∀ b, res.1[b]?.getD false = true → w b * w b = w b) ∧
      (∀ u v, Opt.Inline.hasExclPair res.2 u v = true → w u * w v = 0) := by
  have hfold :
      let res := Opt.Inline.evalFactCert numWires rows excluded cert
      (∀ b, res.1[b]?.getD false = true → w b * w b = w b) ∧ ExclPairsSound w res.2 := by
    unfold Opt.Inline.evalFactCert
    refine foldIdx_inv
      (fun acc : Array Bool × Opt.Inline.ExclPairs ↦
        (∀ b, acc.1[b]?.getD false = true → w b * w b = w b) ∧ ExclPairsSound w acc.2)
      ⟨fun b hb ↦ by
        rw [Array.getElem?_replicate] at hb
        split at hb <;> simp at hb,
       fun pr hpr ↦ by simp at hpr⟩ ?_
    intro idx _ acc ⟨hB, hE⟩
    obtain ⟨isBool, excl⟩ := acc
    dsimp only at hB hE ⊢
    cases hs : Opt.Inline.checkFactStep numWires rows excluded isBool excl cert[idx] with
    | none => exact ⟨hB, hE⟩
    | some out =>
      have hout := checkFactStep_sound h0 hrows hB hE hs
      cases out with
      | bool b0 =>
        refine ⟨fun b hb ↦ ?_, hE⟩
        rw [Array.getElem?_setIfInBounds] at hb
        split at hb
        · split at hb
          · rename_i heq _
            subst heq
            exact hout
          · simp at hb
        · exact hB b hb
      | excl u v =>
        exact ⟨hB, insertExclPair_sound hE hout⟩
  exact ⟨hfold.1, fun _ _ h ↦ hasExclPair_sound hfold.2 h⟩

/-! ### Row mentions helper -/

/-- If `rowMentions y q = false` then `q` has no term at wire `y`. -/
theorem not_mem_of_rowMentions_false {y : ℕ} {q : NormalQuadratic p}
    (h : Opt.Inline.rowMentions y q = false) :
    ∀ t ∈ q.A ++ q.B ++ q.C, t.1 ≠ y := by
  unfold Opt.Inline.rowMentions at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq] at h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact h.1.1 t ht
    · exact h.1.2 t ht
  · exact h.2 t ht

/-! ### Atomic step 1 (`applyRowRewrite`) -/

/-- Validated conditions unpacked from a successful `applyRowRewrite` call. -/
private inductive RowRewriteSpec [Fact p.Prime] (rows : Opt.Rows p) (j : ℕ)
    (cert : Opt.Inline.BoolCert p) (q' : NormalQuadratic p)
    (out : Opt.Rows p × Opt.RowsOrigin) : Prop where
  | mk
      (out_eq : out = ({ rows with rows := rows.rows.setIfInBounds j q' }, .id))
      (qj : NormalQuadratic p)
      (hqj : rows.rows[j]? = some qj)
      (hjlt : j < rows.rows.size)
      (q'_can : CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
        CanonicalOver rows.numWires q'.C)
      (excluded : Array Bool)
      (excl_ne : ∀ r, r < rows.rows.size → excluded[r]?.getD false = false → r ≠ j)
      (equiv_holds : ∀ (w : ℕ → ZMod p), w 0 = 1 →
        (∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
          rows.rows[r]? = some q → q.Holds w) →
        (q'.Holds w ↔ qj.Holds w))

/-- Unpack validation checks from a successful `applyRowRewrite` call. -/
private theorem applyRowRewrite_spec [Fact p.Prime] {rows : Opt.Rows p}
    {j : ℕ} {cert : Opt.Inline.BoolCert p} {q' : NormalQuadratic p}
    {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyRowRewrite rows j cert q' = some out) :
    RowRewriteSpec rows j cert q' out := by
  unfold Opt.Inline.applyRowRewrite at h
  cases hqj : rows.rows[j]? with
  | none => rw [hqj] at h; cases h
  | some qj =>
    rw [hqj] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcan
      have hcan : (Opt.Poly4.isCanonicalOver rows.numWires q'.A = true ∧
          Opt.Poly4.isCanonicalOver rows.numWires q'.B = true) ∧
          Opt.Poly4.isCanonicalOver rows.numWires q'.C = true := by
        cases hA : Opt.Poly4.isCanonicalOver rows.numWires q'.A <;>
          cases hB : Opt.Poly4.isCanonicalOver rows.numWires q'.B <;>
          cases hC : Opt.Poly4.isCanonicalOver rows.numWires q'.C <;>
          simp [hA, hB, hC] at hcan ⊢
      have hq'Can : CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
          CanonicalOver rows.numWires q'.C :=
        ⟨isCanonicalOver_iff.mp hcan.1.1, isCanonicalOver_iff.mp hcan.1.2,
          isCanonicalOver_iff.mp hcan.2⟩
      split at h
      · rename_i hred
        obtain rfl := Option.some.inj h
        have hjlt : j < rows.rows.size := (Array.getElem?_eq_some_iff.mp hqj).1
        set excluded := (Array.replicate rows.rows.size false).setIfInBounds j true
        set res := Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert
        have hexcl : ∀ r, r < rows.rows.size → excluded[r]?.getD false = false → r ≠ j := by
          intro r hr hne e
          subst e
          simp only [excluded, Array.getElem?_setIfInBounds, Array.size_replicate, hr,
            ↓reduceIte, Option.getD_some, Bool.true_eq_false] at hne
        have heqv : ∀ (w : ℕ → ZMod p), w 0 = 1 →
            (∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
              rows.rows[r]? = some q → q.Holds w) →
            (q'.Holds w ↔ qj.Holds w) := by
          intro w h0 hrest
          obtain ⟨hb, he⟩ := evalFactCert_sound (numWires := rows.numWires) (cert := cert) h0 hrest
          have h0red : Opt.Poly4.eval w (Opt.Poly4.reduceEnv (fun b ↦ res.1[b]?.getD false)
              (Opt.Inline.hasExclPair res.2)
              (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') (Opt.Poly4.ofQuadratic qj))) = 0 := by
            rw [List.isEmpty_iff.mp hred]; rfl
          rw [eval_poly4_reduceEnv w _ _ hb he, eval_poly4_sub, sub_eq_zero] at h0red
          rw [holds_iff_eval_ofQuadratic_eq_zero h0, holds_iff_eval_ofQuadratic_eq_zero h0, h0red]
        exact ⟨rfl, qj, hqj, hjlt, hq'Can, excluded, hexcl, heqv⟩
      · cases h

/-- `applyRowRewrite` preserves well-formedness and layout invariants. -/
theorem applyRowRewrite_wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {cert : Opt.Inline.BoolCert p} {q' : NormalQuadratic p}
    {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyRowRewrite rows j cert q' = some out) :
    RowsPassWF rows out := by
  obtain ⟨hout, _, _, hjlt, hq'Can, _, _, _⟩ := applyRowRewrite_spec h
  rw [hout]
  refine ⟨⟨hwf.1, fun q hq ↦ ?_⟩, rfl, fun _ _ ↦ rfl, fun _ hj ↦ hj, le_rfl,
    by simp [Array.size_setIfInBounds]⟩
  obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
  rw [Array.getElem?_setIfInBounds] at hrget
  split at hrget
  · obtain rfl := Option.some.inj hrget
    exact hq'Can
  · exact hwf.2 q (Array.mem_of_getElem? hrget)

/-- `applyRowRewrite` is sound with the identity witness lift. -/
theorem applyRowRewrite_sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {cert : Opt.Inline.BoolCert p} {q' : NormalQuadratic p}
    {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyRowRewrite rows j cert q' = some out) :
    RowsPassSound rows out id := by
  obtain ⟨hout, qj, hqj, hjlt, _, excluded, hexcl, heqv⟩ := applyRowRewrite_spec h
  refine ⟨applyRowRewrite_wf hwf h, ?_, fun _ _ _ ↦ rfl⟩
  rw [hout]
  intro w ⟨h0, hsat⟩
  have hother : ∀ r q, r < rows.rows.size → r ≠ j → rows.rows[r]? = some q → q.Holds w := by
    intro r q hr hne hget
    have hget' : (rows.rows.setIfInBounds j q')[r]? = some q := by
      rw [Array.getElem?_setIfInBounds, if_neg (Ne.symm hne)]
      exact hget
    exact hsat q (Array.mem_of_getElem? hget')
  have hrest : ∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
      rows.rows[r]? = some q → q.Holds w :=
    fun r q hr hex hget ↦ hother r q hr (hexcl r hr hex) hget
  have hq'H : q'.Holds w := by
    have hget' : (rows.rows.setIfInBounds j q')[j]? = some q' := by
      rw [Array.getElem?_setIfInBounds, if_pos rfl, if_pos hjlt]
    exact hsat q' (Array.mem_of_getElem? hget')
  refine ⟨h0, fun q hq ↦ ?_⟩
  obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
  have hrlt : r < rows.rows.size := (Array.getElem?_eq_some_iff.mp hrget).1
  by_cases hrj : r = j
  · subst hrj
    rw [hqj, Option.some.injEq] at hrget
    subst hrget
    exact (heqv w h0 hrest).mp hq'H
  · exact hother r q hrlt hrj hrget

/-- `applyRowRewrite` is complete for every witness. -/
theorem applyRowRewrite_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {cert : Opt.Inline.BoolCert p} {q' : NormalQuadratic p}
    {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyRowRewrite rows j cert q' = some out) :
    RowsPassComplete (fun _ ↦ True) rows out := by
  obtain ⟨hout, qj, hqj, hjlt, _, excluded, _, heqv⟩ := applyRowRewrite_spec h
  refine ⟨applyRowRewrite_wf hwf h, ?_⟩
  rw [hout]
  intro w _ ⟨h0, hrows⟩
  have hrest : ∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
      rows.rows[r]? = some q → q.Holds w :=
    fun _ q _ _ hget ↦ hrows q (Array.mem_of_getElem? hget)
  refine ⟨h0, fun q hq ↦ ?_⟩
  obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
  rw [Array.getElem?_setIfInBounds] at hrget
  split at hrget
  · obtain rfl := Option.some.inj hrget
    exact (heqv w h0 hrest).mpr (hrows qj (Array.mem_of_getElem? hqj))
  · exact hrows q (Array.mem_of_getElem? hrget)

/-- `applyRowRewrite` is both sound and complete for every witness. -/
theorem applyRowRewrite_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {cert : Opt.Inline.BoolCert p} {q' : NormalQuadratic p}
    {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyRowRewrite rows j cert q' = some out) :
    RowsPassEquiv rows out id :=
  { applyRowRewrite_sound hwf h, applyRowRewrite_complete hwf h with }

/-! ### Atomic step 2 (`applyWireInline`) -/

/-- Validated conditions unpacked from a successful `applyWireInline` call. -/
private inductive WireInlineSpec [Fact p.Prime] (rows : Opt.Rows p) (y d : ℕ)
    (P_y : Opt.Poly4 p) (cert : Opt.Inline.BoolCert p)
    (out : Opt.Rows p × Opt.RowsOrigin) : Prop where
  | mk
      (y_gt : rows.numInputs < y)
      (y_lt : y < rows.numWires)
      (not_mentions_y : Opt.Poly4.mentionsVar y P_y = false)
      (qd : NormalQuadratic p)
      (hqd : rows.rows[d]? = some qd)
      (c : ZMod p)
      (c_ne : (c.val != 0) = true)
      (def_eq : (Opt.Poly4.sub (Opt.Poly4.ofQuadratic qd)
        (Opt.Poly4.scale c (Opt.Poly4.sub (Opt.Poly4.var y) P_y))).isEmpty = true)
      (replMap : Array (Option (NormalQuadratic p)))
      (excluded : Array Bool)
      (updated : Array (NormalQuadratic p))
      (kept : Array ℕ)
      (out_eq : out = Opt.Rows.select { rows with rows := updated } kept)
      (upd_get : ∀ i < rows.rows.size, updated[i]? = match replMap[i]?.getD none with
        | some q' => some q'
        | none => rows.rows[i]?)
      (kept_le : kept.size ≤ rows.rows.size)
      (kept_mem : ∀ i, i ∈ kept ↔ i < rows.rows.size ∧ i ≠ d)
      (upd_wf : ({ rows with rows := updated } : Opt.Rows p).WF)
      (excl_rel : ∀ r < rows.rows.size, excluded[r]?.getD false = false →
        r ≠ d ∧ replMap[r]?.getD none = none)
      (rows_prop : ∀ i < rows.rows.size, i ≠ d →
        match rows.rows[i]?, replMap[i]?.getD none with
        | some qi, some q' =>
          (CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
            CanonicalOver rows.numWires q'.C) ∧
          Opt.Inline.rowMentions y q' = false ∧
          ∃ subF, Opt.Poly4.substVar? y P_y (Opt.Poly4.ofQuadratic qi) = some subF ∧
            (Opt.Poly4.reduceEnv
              (fun b ↦ (Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert).1[b]?.getD false)
              (Opt.Inline.hasExclPair (Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert).2)
              (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)).isEmpty = true
        | some qi, none => Opt.Inline.rowMentions y qi = false
        | none, _ => False)

/-- Unpack validation checks from a successful `applyWireInline` call. -/
private theorem applyWireInline_spec [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {y d : ℕ} {P_y : Opt.Poly4 p} {cert : Opt.Inline.BoolCert p}
    {repls : Array (ℕ × NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyWireInline rows y d P_y cert repls = some out) :
    WireInlineSpec rows y d P_y cert out := by
  unfold Opt.Inline.applyWireInline at h
  split at h
  · cases h
  · rename_i hyb
    have hyb' : (rows.numInputs < y ∧ y < rows.numWires) ∧ Opt.Poly4.mentionsVar y P_y = false := by
      cases h1 : decide (rows.numInputs < y) <;> cases h2 : decide (y < rows.numWires) <;>
        cases h3 : Opt.Poly4.mentionsVar y P_y <;> simp [h1, h2, h3] at hyb ⊢
      exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    obtain ⟨⟨hyIn, hyW⟩, hnotY⟩ := hyb'
    have hyPos : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le _) hyIn
    have hyNe0 : y ≠ 0 := Nat.ne_of_gt hyPos
    cases hqd : rows.rows[d]? with
    | none => rw [hqd] at h; cases h
    | some qd =>
      rw [hqd] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hdef
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hdef
        obtain ⟨hcNe, hdefEq⟩ := hdef
        set m := rows.rows.size
        set initRepl : Array (Option (NormalQuadratic p)) := Array.replicate m none
        set initExcl : Array Bool := (Array.replicate m false).setIfInBounds d true
        set buildRes := Opt.foldIdx repls (true, initRepl, initExcl) fun (ok, rm, ex) (j, q') _ ↦
          if !ok then (false, rm, ex)
          else if j < m && j != d && (rm[j]?.getD none).isNone then
            (true, rm.setIfInBounds j (some q'), ex.setIfInBounds j true)
          else (false, rm, ex)
        rcases hbr : buildRes with ⟨okBuild, replMap, excluded⟩
        rw [hbr] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hokB
          have hokB' : okBuild = true := by simpa using hokB
          have hbuildInv : replMap.size = m ∧ excluded.size = m ∧
              ∀ i < m, excluded[i]?.getD false = false → i ≠ d ∧ replMap[i]?.getD none = none := by
            have hi := Opt.foldIdx_induction
              (as := repls) (init := (true, initRepl, initExcl))
              (f := fun (ok, rm, ex) (j, q') _ ↦
                if !ok then (false, rm, ex)
                else if j < m && j != d && (rm[j]?.getD none).isNone then
                  (true, rm.setIfInBounds j (some q'), ex.setIfInBounds j true)
                else (false, rm, ex))
              (P := fun _ acc ↦ acc.2.1.size = m ∧ acc.2.2.size = m ∧
                ∀ i < m, acc.2.2[i]?.getD false = false → i ≠ d ∧ acc.2.1[i]?.getD none = none)
              ⟨Array.size_replicate .., by simp [initExcl], fun i hi hex ↦ by
                refine ⟨fun eid ↦ ?_, by simp [initRepl, hi]⟩
                subst eid
                simp only [initExcl, Array.getElem?_setIfInBounds, Array.size_replicate, hi,
                  ↓reduceIte, Option.getD_some, Bool.true_eq_false] at hex⟩
              fun idx hidx acc ⟨hsz1, hsz2, hrel⟩ ↦ by
                obtain ⟨ok, rm, ex⟩ := acc
                obtain ⟨j, q'⟩ := repls[idx]
                dsimp only at hsz1 hsz2 hrel ⊢
                split
                · exact ⟨hsz1, hsz2, hrel⟩
                · split
                  · refine ⟨by simp [hsz1], by simp [hsz2], fun i hi hex ↦ ?_⟩
                    rw [Array.getElem?_setIfInBounds] at hex
                    by_cases hij : j = i
                    · subst hij
                      rw [if_pos rfl, if_pos (by omega)] at hex
                      simp at hex
                    · rw [if_neg hij] at hex
                      obtain ⟨hne, hrm⟩ := hrel i hi hex
                      refine ⟨hne, ?_⟩
                      rw [Array.getElem?_setIfInBounds, if_neg hij]
                      exact hrm
                  · exact ⟨hsz1, hsz2, hrel⟩
            change (buildRes.2.1.size = m ∧ buildRes.2.2.size = m ∧
              ∀ i < m, buildRes.2.2[i]?.getD false = false →
                i ≠ d ∧ buildRes.2.1[i]?.getD none = none) at hi
            rw [hbr] at hi
            exact hi
          obtain ⟨hrmSz, hexSz, hexRel⟩ := hbuildInv
          set res := Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert
          set isBool : ℕ → Bool := fun b ↦ res.1[b]?.getD false
          set isExcl : ℕ → ℕ → Bool := Opt.Inline.hasExclPair res.2
          set okRows := Opt.foldRange 0 m true fun ok i ↦
            if !ok || i == d then ok
            else
              match rows.rows[i]?, replMap[i]?.getD none with
              | some qi, some q' =>
                Opt.Poly4.isCanonicalOver rows.numWires q'.A &&
                Opt.Poly4.isCanonicalOver rows.numWires q'.B &&
                Opt.Poly4.isCanonicalOver rows.numWires q'.C &&
                !Opt.Inline.rowMentions y q' &&
                match Opt.Poly4.substVar? y P_y (Opt.Poly4.ofQuadratic qi) with
                | some subF =>
                  (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)).isEmpty
                | none => false
              | some qi, none => !Opt.Inline.rowMentions y qi
              | none, _ => false
          split at h
          · cases h
          · rename_i hokR
            have hokR' : okRows = true := by
              cases hok : okRows
              · change (!okRows) = true → False at hokR
                exact False.elim (hokR (by simp [hok]))
              · rfl
            obtain rfl := Option.some.inj h
            have hrowsProp : ∀ i < m, i ≠ d →
                match rows.rows[i]?, replMap[i]?.getD none with
                | some qi, some q' =>
                  (CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
                    CanonicalOver rows.numWires q'.C) ∧
                  Opt.Inline.rowMentions y q' = false ∧
                  ∃ subF, Opt.Poly4.substVar? y P_y (Opt.Poly4.ofQuadratic qi) = some subF ∧
                    (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)).isEmpty = true
                | some qi, none => Opt.Inline.rowMentions y qi = false
                | none, _ => False := by
              have hfold := foldRange_induction (n := m) (init := true)
                (f := fun ok i ↦
                  if !ok || i == d then ok
                  else
                    match rows.rows[i]?, replMap[i]?.getD none with
                    | some qi, some q' =>
                      Opt.Poly4.isCanonicalOver rows.numWires q'.A &&
                      Opt.Poly4.isCanonicalOver rows.numWires q'.B &&
                      Opt.Poly4.isCanonicalOver rows.numWires q'.C &&
                      !Opt.Inline.rowMentions y q' &&
                      match Opt.Poly4.substVar? y P_y (Opt.Poly4.ofQuadratic qi) with
                      | some subF =>
                        (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)).isEmpty
                      | none => false
                    | some qi, none => !Opt.Inline.rowMentions y qi
                    | none, _ => false)
                (P := fun k acc ↦ acc = true → ∀ i < k, i ≠ d →
                  match rows.rows[i]?, replMap[i]?.getD none with
                  | some qi, some q' =>
                    (CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
                      CanonicalOver rows.numWires q'.C) ∧
                    Opt.Inline.rowMentions y q' = false ∧
                    ∃ subF, Opt.Poly4.substVar? y P_y (Opt.Poly4.ofQuadratic qi) = some subF ∧
                      (Opt.Poly4.reduceEnv isBool isExcl (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)).isEmpty = true
                  | some qi, none => Opt.Inline.rowMentions y qi = false
                  | none, _ => False)
                (fun _ i hi ↦ absurd hi (Nat.not_lt_zero i))
                (fun k acc hk ih hnext i hi hid ↦ by
                  by_cases hacc : acc = true
                  · subst hacc
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                    · exact ih rfl i hlt hid
                    · have hkd : (i == d) = false := beq_false_of_ne hid
                      rw [Bool.not_true, Bool.false_or, hkd, if_neg (by decide)] at hnext
                      cases hri : rows.rows[i]? with
                      | none => rw [hri] at hnext; cases hnext
                      | some qi =>
                        rw [hri] at hnext
                        cases hrm : replMap[i]?.getD none with
                        | none =>
                          rw [hrm] at hnext
                          simpa using hnext
                        | some q' =>
                          rw [hrm] at hnext
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnext
                          refine ⟨⟨isCanonicalOver_iff.mp hnext.1.1.1.1,
                            isCanonicalOver_iff.mp hnext.1.1.1.2,
                            isCanonicalOver_iff.mp hnext.1.1.2⟩, hnext.1.2, ?_⟩
                          cases hsub : Opt.Poly4.substVar? y P_y (Opt.Poly4.ofQuadratic qi) with
                          | none => rw [hsub] at hnext; cases hnext.2
                          | some subF =>
                            rw [hsub] at hnext
                            exact ⟨subF, rfl, hnext.2⟩
                  · have hf : acc = false := Bool.eq_false_iff.mpr hacc
                    subst hf
                    rw [Bool.not_false, Bool.true_or, if_pos rfl] at hnext
                    cases hnext)
              exact hfold hokR'
            set updated := Opt.foldIdx replMap rows.rows fun arr opt i ↦
              match opt with
              | some q' => arr.setIfInBounds i q'
              | none => arr
            set kept : Array ℕ := Opt.foldRange 0 m (.emptyWithCapacity (m - 1)) fun out i ↦
              if i == d then out else out.push i
            have hupd : updated.size = m ∧ ∀ i < m,
                updated[i]? = match replMap[i]?.getD none with
                  | some q' => some q'
                  | none => rows.rows[i]? := by
              have hfu := Opt.foldIdx_induction (as := replMap) (init := rows.rows)
                (f := fun arr opt i ↦ match opt with | some q' => arr.setIfInBounds i q' | none => arr)
                (P := fun k arr ↦ arr.size = m ∧ ∀ i < m,
                  arr[i]? = if i < k then
                    match replMap[i]?.getD none with | some q' => some q' | none => rows.rows[i]?
                  else rows.rows[i]?)
                ⟨rfl, fun i _ ↦ by simp⟩
                fun k hk arr ⟨hsz, hget⟩ ↦ by
                  have hkm : k < m := by omega
                  cases hrmk : replMap[k] with
                  | none =>
                    refine ⟨hsz, fun i hi ↦ ?_⟩
                    rw [hget i hi]
                    by_cases hik : i < k
                    · rw [if_pos hik, if_pos (Nat.lt_succ_of_lt hik)]
                    · by_cases hieq : i = k
                      · subst hieq
                        rw [if_neg hik, if_pos (Nat.lt_succ_self i), Array.getElem?_eq_getElem hk,
                          hrmk, Option.getD_some]
                      · rw [if_neg hik, if_neg (by omega)]
                  | some q' =>
                    refine ⟨by rw [Array.size_setIfInBounds, hsz], fun i hi ↦ ?_⟩
                    rw [Array.getElem?_setIfInBounds]
                    by_cases hki : k = i
                    · subst hki
                      rw [if_pos rfl, if_pos (by omega), if_pos (Nat.lt_succ_self k),
                        Array.getElem?_eq_getElem hk, hrmk, Option.getD_some]
                    · rw [if_neg hki, hget i hi]
                      by_cases hik : i < k
                      · rw [if_pos hik, if_pos (Nat.lt_succ_of_lt hik)]
                      · rw [if_neg hik, if_neg (by omega)]
              refine ⟨hfu.1, fun i hi ↦ ?_⟩
              have := hfu.2 i hi
              rwa [hrmSz, if_pos hi] at this
            have hkept : kept.size ≤ m ∧ ∀ i, i ∈ kept ↔ i < m ∧ i ≠ d := by
              have hfk := foldRange_induction (n := m) (init := (.emptyWithCapacity (m - 1) : Array ℕ))
                (f := fun out i ↦ if i == d then out else out.push i)
                (P := fun k out ↦ out.size ≤ k ∧ ∀ i, i ∈ out ↔ i < k ∧ i ≠ d)
                ⟨Nat.zero_le _, fun i ↦ by simp⟩
                fun k out _ ⟨hsz, hmem⟩ ↦ by
                  split
                  · rename_i hkd
                    have heq : k = d := beq_iff_eq.mp hkd
                    refine ⟨Nat.le_succ_of_le hsz, fun i ↦ ?_⟩
                    rw [hmem]
                    constructor
                    · rintro ⟨hlt, hne⟩; exact ⟨Nat.lt_succ_of_lt hlt, hne⟩
                    · rintro ⟨hlt, hne⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
                      · exact ⟨h1, hne⟩
                      · exact absurd heq hne
                  · rename_i hkd
                    have hne : k ≠ d := fun e ↦ hkd (beq_iff_eq.mpr e)
                    refine ⟨by rw [Array.size_push]; omega, fun i ↦ ?_⟩
                    rw [Array.mem_push, hmem]
                    constructor
                    · rintro (⟨hlt, hne'⟩ | rfl)
                      · exact ⟨Nat.lt_succ_of_lt hlt, hne'⟩
                      · exact ⟨Nat.lt_succ_self _, hne⟩
                    · rintro ⟨hlt, hne'⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
                      · exact Or.inl ⟨h1, hne'⟩
                      · exact Or.inr rfl
              exact hfk
            have hupdWF : ({ rows with rows := updated } : Opt.Rows p).WF := by
              refine ⟨hwf.1, fun q hq ↦ ?_⟩
              obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hq
              have him : i < m := by
                have h1 := (Array.getElem?_eq_some_iff.mp hi).1
                rw [hupd.1] at h1; exact h1
              rw [hupd.2 i him] at hi
              by_cases hid : i = d
              · subst hid
                have hrmd : replMap[i]?.getD none = none := by
                  have := hexRel i him
                  -- Use `okBuild` or check cases on `replMap[i]?`
                  cases hrm : replMap[i]?.getD none with
                  | none => rfl
                  | some q' =>
                    have hrmNone : replMap[i]?.getD none = none := by
                      have hne : ∀ idx < repls.size,
                          (Opt.foldIdx repls (true, initRepl, initExcl) fun (ok, rm, ex) (j, q') _ ↦
                            if !ok then (false, rm, ex)
                            else if j < m && j != i && (rm[j]?.getD none).isNone then
                              (true, rm.setIfInBounds j (some q'), ex.setIfInBounds j true)
                            else (false, rm, ex)).2.1[i]?.getD none = none := by
                        intro _ _
                        have hinvD := Opt.foldIdx_induction (as := repls)
                          (init := (true, initRepl, initExcl))
                          (f := fun (ok, rm, ex) (j, q') _ ↦
                            if !ok then (false, rm, ex)
                            else if j < m && j != i && (rm[j]?.getD none).isNone then
                              (true, rm.setIfInBounds j (some q'), ex.setIfInBounds j true)
                            else (false, rm, ex))
                          (P := fun _ acc ↦ acc.2.1[i]?.getD none = none)
                          (by simp [initRepl, him])
                          (fun k hk acc hacc ↦ by
                            obtain ⟨ok, rm, ex⟩ := acc
                            obtain ⟨j, q''⟩ := repls[k]
                            dsimp only at hacc ⊢
                            split
                            · exact hacc
                            · split
                              · rename_i hc
                                simp only [Bool.and_eq_true, bne_iff_ne] at hc
                                rw [Array.getElem?_setIfInBounds, if_neg hc.1.2]
                                exact hacc
                              · exact hacc)
                        exact hinvD
                      by_cases hrz : 0 < repls.size
                      · have := hne 0 hrz
                        change buildRes.2.1[i]?.getD none = none at this
                        rw [hbr] at this
                        exact this
                      · have hemp : repls = #[] := Array.eq_empty_of_size_eq_zero (by omega)
                        subst hemp
                        simp [buildRes, Opt.foldIdx, Opt.foldIdx.go] at hbr
                        obtain ⟨-, rfl, -⟩ := hbr
                        simp [initRepl, him]
                    rw [hrmNone] at hrm
                    cases hrm
                rw [hrmd] at hi
                exact hwf.2 q (Array.mem_of_getElem? hi)
              · have hp := hrowsProp i him hid
                cases hrm : replMap[i]?.getD none with
                | none =>
                  rw [hrm] at hi
                  exact hwf.2 q (Array.mem_of_getElem? hi)
                | some q' =>
                  rw [hrm] at hi hp
                  obtain rfl := Option.some.inj hi
                  cases hri : rows.rows[i]? with
                  | none => rw [hri] at hp; exact False.elim hp
                  | some qi => rw [hri] at hp; exact hp.1
            exact ⟨hyIn, hyW, hnotY, qd, hqd, _, hcNe, hdefEq, replMap, excluded, updated, kept,
              rfl, hupd.2, hkept.1, hkept.2, hupdWF, hexRel, hrowsProp⟩

/-- `applyWireInline` preserves well-formedness and layout invariants. -/
theorem applyWireInline_wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {y d : ℕ} {P_y : Opt.Poly4 p} {cert : Opt.Inline.BoolCert p}
    {repls : Array (ℕ × NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyWireInline rows y d P_y cert repls = some out) :
    RowsPassWF rows out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, updated, kept, hout, _, hkeptLe, _, hupdWF, _, _⟩ :=
    applyWireInline_spec hwf h
  rw [hout]
  exact ⟨Opt.Rows.select_wf hupdWF, rfl, fun _ _ ↦ rfl, fun _ hj ↦ hj, le_rfl,
    (Opt.Rows.size_select_le _ _).trans hkeptLe⟩

/-- `applyWireInline` is sound via witness reconstruction `Function.update w y (eval w P_y)`. -/
theorem applyWireInline_sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {y d : ℕ} {P_y : Opt.Poly4 p} {cert : Opt.Inline.BoolCert p}
    {repls : Array (ℕ × NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyWireInline rows y d P_y cert repls = some out) :
    RowsPassSound rows out (fun w ↦ Function.update w y (Opt.Poly4.eval w P_y)) := by
  obtain ⟨hyIn, _, hnotY, qd, hqd, _, _, hdefEq, replMap, excluded, updated, kept,
    hout, hupdGet, _, hkeptMem, _, hexRel, hrowsProp⟩ := applyWireInline_spec hwf h
  have hyPos : 0 < y := by omega
  have hyNe0 : y ≠ 0 := by omega
  refine ⟨applyWireInline_wf hwf h, ?_, fun w i hi ↦ Function.update_of_ne (by omega) ..⟩
  rw [hout]
  intro w ⟨h0, hsat⟩
  have hrest : ∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
      rows.rows[r]? = some q → q.Holds w := by
    intro r q hr hex hget
    obtain ⟨hrd, hrm⟩ := hexRel r hr hex
    have hmem : q ∈ (Opt.Rows.select { rows with rows := updated } kept).1.rows := by
      rw [Opt.Rows.mem_select]
      refine ⟨r, (hkeptMem r).mpr ⟨hr, hrd⟩, ?_⟩
      rw [hupdGet r hr, hrm]
      exact hget
    exact hsat q hmem
  obtain ⟨hb, he⟩ := evalFactCert_sound (numWires := rows.numWires) (cert := cert) h0 hrest
  set w' := Function.update w y (Opt.Poly4.eval w P_y)
  have hw'0 : w' 0 = 1 := by
    dsimp only [w']
    rw [Function.update_of_ne (Ne.symm hyNe0), h0]
  refine ⟨hw'0, fun q hq ↦ ?_⟩
  obtain ⟨i, higet⟩ := Array.mem_iff_getElem?.mp hq
  have him : i < rows.rows.size := (Array.getElem?_eq_some_iff.mp higet).1
  by_cases hid : i = d
  · subst hid
    rw [hqd, Option.some.injEq] at higet
    subst higet
    rw [holds_iff_eval_ofQuadratic_eq_zero hw'0]
    rw [eval_eq_of_sub_isEmpty hdefEq w', eval_poly4_scale, eval_poly4_sub,
      eval_poly4_var_pos w' hyPos]
    dsimp only [w']
    rw [Function.update_self, eval_update_of_not_mentionsVar w _ hnotY, sub_self,
      mul_zero]
  · have hp := hrowsProp i him hid
    rw [higet] at hp
    cases hrm : replMap[i]?.getD none with
    | none =>
      rw [hrm] at hp
      have hmem : q ∈ (Opt.Rows.select { rows with rows := updated } kept).1.rows := by
        rw [Opt.Rows.mem_select]
        refine ⟨i, (hkeptMem i).mpr ⟨him, hid⟩, ?_⟩
        rw [hupdGet i him, hrm]
        exact higet
      have hqw : q.Holds w := hsat q hmem
      have hne := not_mem_of_rowMentions_false hp
      exact (holds_congr fun t ht ↦ Function.update_of_ne (hne t ht) ..).mpr hqw
    | some q' =>
      rw [hrm] at hp
      obtain ⟨_, _, subF, hsub, hred⟩ := hp
      have hmem : q' ∈ (Opt.Rows.select { rows with rows := updated } kept).1.rows := by
        rw [Opt.Rows.mem_select]
        refine ⟨i, (hkeptMem i).mpr ⟨him, hid⟩, ?_⟩
        rw [hupdGet i him, hrm]
      have hq'0 := (holds_iff_eval_ofQuadratic_eq_zero h0 q').mp (hsat q' hmem)
      have hred0 : Opt.Poly4.eval w (Opt.Poly4.reduceEnv
          (fun b ↦ (Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert).1[b]?.getD false)
          (Opt.Inline.hasExclPair (Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert).2)
          (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)) = 0 := by
        rw [List.isEmpty_iff.mp hred]; rfl
      rw [eval_poly4_reduceEnv w _ _ hb he, eval_poly4_sub, hq'0, zero_sub, neg_eq_zero] at hred0
      rw [holds_iff_eval_ofQuadratic_eq_zero hw'0]
      rw [← eval_substVar? w hnotY hsub]
      exact hred0

/-- `applyWireInline` is complete for every witness. -/
theorem applyWireInline_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {y d : ℕ} {P_y : Opt.Poly4 p} {cert : Opt.Inline.BoolCert p}
    {repls : Array (ℕ × NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyWireInline rows y d P_y cert repls = some out) :
    RowsPassComplete (fun _ ↦ True) rows out := by
  obtain ⟨hyIn, _, hnotY, qd, hqd, _, hcNe, hdefEq, replMap, excluded, updated, kept,
    hout, hupdGet, _, hkeptMem, _, _, hrowsProp⟩ := applyWireInline_spec hwf h
  have hyPos : 0 < y := by omega
  refine ⟨applyWireInline_wf hwf h, ?_⟩
  rw [hout]
  intro w _ ⟨h0, hrows⟩
  have hrest : ∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
      rows.rows[r]? = some q → q.Holds w :=
    fun _ q _ _ hget ↦ hrows q (Array.mem_of_getElem? hget)
  obtain ⟨hb, he⟩ := evalFactCert_sound (numWires := rows.numWires) (cert := cert) h0 hrest
  have hqd0 := (holds_iff_eval_ofQuadratic_eq_zero h0 qd).mp
    (hrows qd (Array.mem_of_getElem? hqd))
  have hwy : w y = Opt.Poly4.eval w P_y := wireDef_eq hyPos hcNe hdefEq hqd0
  have hupdEq : Function.update w y (Opt.Poly4.eval w P_y) = w := by
    rw [← hwy, Function.update_eq_self]
  refine ⟨h0, fun q hq ↦ ?_⟩
  rw [Opt.Rows.mem_select] at hq
  obtain ⟨i, hikept, hget⟩ := hq
  obtain ⟨him, hid⟩ := (hkeptMem i).mp hikept
  change updated[i]? = some q at hget
  rw [hupdGet i him] at hget
  have hp := hrowsProp i him hid
  cases hrm : replMap[i]?.getD none with
  | none =>
    rw [hrm] at hget
    exact hrows q (Array.mem_of_getElem? hget)
  | some q' =>
    rw [hrm] at hget hp
    obtain rfl := Option.some.inj hget
    cases hri : rows.rows[i]? with
    | none => rw [hri] at hp; exact False.elim hp
    | some qi =>
      rw [hri] at hp
      obtain ⟨_, _, subF, hsub, hred⟩ := hp
      have hqi0 := (holds_iff_eval_ofQuadratic_eq_zero h0 qi).mp
        (hrows qi (Array.mem_of_getElem? hri))
      have hsub0 : Opt.Poly4.eval w subF = 0 := by
        rw [eval_substVar? w hnotY hsub, hupdEq, hqi0]
      have hred0 : Opt.Poly4.eval w (Opt.Poly4.reduceEnv
          (fun b ↦ (Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert).1[b]?.getD false)
          (Opt.Inline.hasExclPair (Opt.Inline.evalFactCert rows.numWires rows.rows excluded cert).2)
          (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q') subF)) = 0 := by
        rw [List.isEmpty_iff.mp hred]; rfl
      rw [eval_poly4_reduceEnv w _ _ hb he, eval_poly4_sub, hsub0, sub_zero] at hred0
      exact (holds_iff_eval_ofQuadratic_eq_zero h0 q').mpr hred0

/-- `applyWireInline` is both sound and complete for every witness. -/
theorem applyWireInline_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {y d : ℕ} {P_y : Opt.Poly4 p} {cert : Opt.Inline.BoolCert p}
    {repls : Array (ℕ × NormalQuadratic p)} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyWireInline rows y d P_y cert repls = some out) :
    RowsPassEquiv rows out (fun w ↦ Function.update w y (Opt.Poly4.eval w P_y)) :=
  { applyWireInline_sound hwf h, applyWireInline_complete hwf h with }

/-! ### Composing steps along `runWithLog` -/

/-- Empty inline log keeps the witness unchanged. -/
theorem applyBack_empty [Fact p.Prime] (w : ℕ → ZMod p) :
    Opt.Inline.applyBack #[] w = w := by
  simp [Opt.Inline.applyBack, Opt.foldRange_eq]

/-- Appending `(y, P)` to the inline log applies `Function.update _ y (eval _ P)` first in `applyBack`. -/
theorem applyBack_push [Fact p.Prime] (log : Opt.Inline.InlineLog p) (y : ℕ) (P : Opt.Poly4 p)
    (w : ℕ → ZMod p) :
    Opt.Inline.applyBack (log.push (y, P)) w =
      Opt.Inline.applyBack log (Function.update w y (Opt.Poly4.eval w P)) := by
  unfold Opt.Inline.applyBack
  rw [Array.size_push, Opt.foldRange_eq, Opt.foldRange_eq]
  simp only [Nat.sub_zero, List.range'_succ, List.foldl_cons, Nat.add_sub_cancel,
    Array.getElem?_push_size]
  have hmap : ∀ n s, List.range' (s + 1) n = (List.range' s n).map (· + 1) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      simp only [List.range'_succ, List.map_cons, ih (s + 1)]
  rw [hmap log.size 0, List.foldl_map]
  have hcongr : ∀ (l : List ℕ), (∀ k ∈ l, k < log.size) →
      ∀ cur : ℕ → ZMod p,
        l.foldl (fun cur k ↦ match (log.push (y, P))[log.size - (k + 1)]? with
          | some (y, P) => Function.update cur y (Opt.Poly4.eval cur P)
          | none => cur) cur =
        l.foldl (fun cur k ↦ match log[log.size - 1 - k]? with
          | some (y, P) => Function.update cur y (Opt.Poly4.eval cur P)
          | none => cur) cur := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons k rest ih =>
      intro hlt cur
      have hk : k < log.size := hlt k List.mem_cons_self
      have hidx : log.size - (k + 1) = log.size - 1 - k := by omega
      have hlt' : log.size - 1 - k < log.size := by omega
      simp only [List.foldl_cons, hidx, Array.getElem?_push_lt hlt',
        ← Array.getElem?_eq_getElem hlt']
      exact ih (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)) _
  exact hcongr (List.range' 0 log.size) (fun k hk ↦ by simpa [List.mem_range'] using hk) _

/-- Initial state satisfies `RowsPassEquiv` on well-formed rows. -/
private theorem init_equiv [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (rows, .id) (Opt.Inline.applyBack #[]) := by
  have hback : Opt.Inline.applyBack (#[] : Opt.Inline.InlineLog p) = id :=
    funext applyBack_empty
  rw [hback]
  exact RowsPassSoundComplete.refl hwf

/-- `stepRowRewrite` preserves `RowsPassEquiv`. -/
private theorem stepRowRewrite_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (j : ℕ) (cert : Opt.Inline.BoolCert p) (q' : NormalQuadratic p) :
    RowsPassEquiv rows (Opt.Inline.stepRowRewrite st j cert q').1.1
      (Opt.Inline.applyBack (Opt.Inline.stepRowRewrite st j cert q').1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepRowRewrite
  dsimp only
  cases hr : Opt.Inline.applyRowRewrite cur j cert q' with
  | none => exact h
  | some out =>
    exact h.trans (applyRowRewrite_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepWireInline` preserves `RowsPassEquiv`. -/
private theorem stepWireInline_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (y d : ℕ) (P_y : Opt.Poly4 p) (cert : Opt.Inline.BoolCert p)
    (repls : Array (ℕ × NormalQuadratic p)) :
    RowsPassEquiv rows (Opt.Inline.stepWireInline st y d P_y cert repls).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepWireInline st y d P_y cert repls).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepWireInline
  dsimp only
  cases hr : Opt.Inline.applyWireInline cur y d P_y cert repls with
  | none => exact h
  | some out =>
    have hback : Opt.Inline.applyBack (log.push (y, P_y)) =
        fun w ↦ Opt.Inline.applyBack log (Function.update w y (Opt.Poly4.eval w P_y)) :=
      funext (applyBack_push log y P_y)
    rw [hback]
    exact h.trans (applyWireInline_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `simplifyBoolRowStep` preserves `RowsPassEquiv`. -/
private theorem simplifyBoolRowStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (idx : Opt.Inline.FactIndex p)
    (acc : Opt.Inline.InlineState p × Bool) (j : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.simplifyBoolRowStep idx acc j).1.1
      (Opt.Inline.applyBack (Opt.Inline.simplifyBoolRowStep idx acc j).1.2) := by
  obtain ⟨st', changed⟩ := acc
  unfold Opt.Inline.simplifyBoolRowStep
  dsimp only at hacc ⊢
  cases st'.1.1.rows[j]? with
  | none => exact hacc
  | some q =>
    dsimp only
    split
    · exact hacc
    · split
      · exact hacc
      · split
        · exact hacc
        · split
          · exact hacc
          · split
            · exact hacc
            · split
              · exact stepRowRewrite_equiv hacc j _ _
              · exact hacc

/-- `simplifyBoolRows` preserves `RowsPassEquiv`. -/
private theorem simplifyBoolRows_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (idx : Opt.Inline.FactIndex p) :
    RowsPassEquiv rows (Opt.Inline.simplifyBoolRows st idx).1.1
      (Opt.Inline.applyBack (Opt.Inline.simplifyBoolRows st idx).1.2) := by
  unfold Opt.Inline.simplifyBoolRows
  split
  · exact h
  · exact foldRange_inv
      (fun acc : Opt.Inline.InlineState p × Bool ↦
        RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) h
      fun j acc _ hacc ↦ simplifyBoolRowStep_equiv idx acc j hacc

/-- `inlineCandStep` preserves `RowsPassEquiv`. -/
private theorem inlineCandStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (idx : Opt.Inline.FactIndex p)
    (useRows : Array (Array ℕ))
    (acc : Opt.Inline.InlineState p × Array (Option ℕ) × Array Bool × Bool)
    (cand : Opt.Inline.InlineCand p)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.inlineCandStep idx useRows acc cand).1.1
      (Opt.Inline.applyBack (Opt.Inline.inlineCandStep idx useRows acc cand).1.2) := by
  obtain ⟨st', o2c, rt, ch⟩ := acc
  unfold Opt.Inline.inlineCandStep
  dsimp only at hacc ⊢
  split
  · exact hacc
  · split
    · exact hacc
    · rename_i dCur _
      split
      · exact hacc
      · rename_i certCur repls _
        split
        · exact stepWireInline_equiv hacc cand.wire dCur cand.rhs certCur repls
        · exact stepWireInline_equiv hacc cand.wire dCur cand.rhs certCur repls

/-- `inlineWiresRound` preserves `RowsPassEquiv`. -/
private theorem inlineWiresRound_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (idx : Opt.Inline.FactIndex p)
    (useRows : Array (Array ℕ)) (mulUses : Array ℕ) :
    RowsPassEquiv rows (Opt.Inline.inlineWiresRound st idx useRows mulUses).1.1
      (Opt.Inline.applyBack (Opt.Inline.inlineWiresRound st idx useRows mulUses).1.2) := by
  unfold Opt.Inline.inlineWiresRound
  dsimp only
  have hfold : ∀ (l : List (Opt.Inline.InlineCand p))
      (acc : Opt.Inline.InlineState p × Array (Option ℕ) × Array Bool × Bool),
      RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2) →
      RowsPassEquiv rows
        (l.foldl (Opt.Inline.inlineCandStep idx useRows) acc).1.1
        (Opt.Inline.applyBack
          (l.foldl (Opt.Inline.inlineCandStep idx useRows) acc).1.2) := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons cand rest ih =>
      intro acc hacc
      rw [List.foldl_cons]
      exact ih _ (inlineCandStep_equiv idx useRows acc cand hacc)
  exact hfold _ _ h

/-- `runRound` preserves `RowsPassEquiv`. -/
private theorem runRound_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2)) :
    RowsPassEquiv rows (Opt.Inline.runRound st).1.1
      (Opt.Inline.applyBack (Opt.Inline.runRound st).1.2) := by
  unfold Opt.Inline.runRound
  dsimp only
  exact inlineWiresRound_equiv (simplifyBoolRows_equiv h _) _ _ _

/-- `runWithLog` satisfies `RowsPassEquiv` on well-formed rows. -/
private theorem runWithLog_equiv [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Opt.Inline.runWithLog rows).1
      (Opt.Inline.applyBack (Opt.Inline.runWithLog rows).2) := by
  unfold Opt.Inline.runWithLog
  have hgo : ∀ (n : ℕ) (st : Opt.Inline.InlineState p),
      RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2) →
      RowsPassEquiv rows (Opt.Inline.runWithLog.go n st).1
        (Opt.Inline.applyBack (Opt.Inline.runWithLog.go n st).2) := by
    intro n
    induction n with
    | zero => intro st hst; exact hst
    | succ n ih =>
      intro st hst
      unfold Opt.Inline.runWithLog.go
      dsimp only
      split
      · exact ih _ (runRound_equiv hst)
      · exact runRound_equiv hst
  exact hgo Opt.Inline.rounds _ (init_equiv hwf)

/-! ### Top-level post-lowering `inline` soundness and completeness -/

/-- Post-lowering `inline` is sound and complete for every witness. -/
theorem inlineRows_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassEquiv rows (Opt.Inline.runRows rows) (Opt.Inline.back rows) :=
  runWithLog_equiv hwf

/-- Post-lowering `inline` preserves well-formedness and layout invariants. -/
theorem inlineRows_wf [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassWF rows (Opt.Inline.runRows rows) :=
  (inlineRows_soundComplete hwf).toRowsPassWF

/-- Post-lowering `inline` is sound via `Opt.Inline.back`. -/
theorem inlineRows_sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassSound rows (Opt.Inline.runRows rows) (Opt.Inline.back rows) :=
  (inlineRows_soundComplete hwf).toRowsPassSound

/-- Post-lowering `inline` is complete for every witness. -/
theorem inlineRows_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    RowsPassComplete (fun _ ↦ True) rows (Opt.Inline.runRows rows) :=
  (inlineRows_soundComplete hwf).toRowsPassComplete

/-- On well-formed rows an output witness lifts to an input witness via `Opt.Inline.back`. -/
theorem _root_.Clap.Opt.Inline.sound [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ w, (Opt.Inline.runRows rows).1.Sat w → rows.Sat (Opt.Inline.back rows w) :=
  (inlineRows_sound hwf).sound

/-- On well-formed rows every input witness satisfies the output rows through the wire map. -/
theorem _root_.Clap.Opt.Inline.complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF) :
    ∀ w, rows.Sat w → (Opt.Inline.runRows rows).1.Sat (w ∘ (Opt.Inline.runRows rows).2.wire) :=
  fun w hw ↦ (inlineRows_complete hwf).complete w trivial hw

end Clap.SoundComplete
