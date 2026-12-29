import Clap.SoundComplete.Stages.RowsPass
import Clap.SoundComplete.Stages.Poly4
import Clap.SoundComplete.Stages.Interval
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

/-! ### Shared helpers for in-place rewrites and row droppers -/

/-- Updating a wire not mentioned by `q` preserves `q.Holds`. -/
private theorem holds_update_of_rowMentions_false [Fact p.Prime] {y : ℕ} {q : NormalQuadratic p}
    (hm : Opt.Inline.rowMentions y q = false) (w : ℕ → ZMod p) (x : ZMod p) :
    q.Holds (Function.update w y x) ↔ q.Holds w := by
  have hnm := not_mem_of_rowMentions_false hm
  have hA : evalCoeffs (Function.update w y x) q.A = evalCoeffs w q.A :=
    evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnm t (by simp [ht])) _ _
  have hB : evalCoeffs (Function.update w y x) q.B = evalCoeffs w q.B :=
    evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnm t (by simp [ht])) _ _
  have hC : evalCoeffs (Function.update w y x) q.C = evalCoeffs w q.C :=
    evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnm t (by simp [ht])) _ _
  simp only [NormalQuadratic.Holds, hA, hB, hC]

/-- Replacing row `j` in place by a canonical equivalent row gives `RowsPassEquiv` with `id`. -/
private theorem setIfInBounds_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {qj q' : NormalQuadratic p} (hqj : rows.rows[j]? = some qj)
    (hq'Can : CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
      CanonicalOver rows.numWires q'.C)
    (heqv : ∀ w : ℕ → ZMod p, w 0 = 1 →
      (∀ r q, r < rows.rows.size → r ≠ j → rows.rows[r]? = some q → q.Holds w) →
      (q'.Holds w ↔ qj.Holds w)) :
    RowsPassEquiv rows ({ rows with rows := rows.rows.setIfInBounds j q' }, .id) id := by
  have hjlt : j < rows.rows.size := (Array.getElem?_eq_some_iff.mp hqj).1
  have hwfOut : RowsPassWF rows ({ rows with rows := rows.rows.setIfInBounds j q' }, .id) := by
    refine ⟨⟨hwf.1, fun q hq ↦ ?_⟩, rfl, fun _ _ ↦ rfl, fun _ h ↦ h, le_rfl,
      by simp [Array.size_setIfInBounds]⟩
    obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
    rw [Array.getElem?_setIfInBounds] at hrget
    split at hrget
    · obtain rfl := Option.some.inj hrget
      exact hq'Can
    · exact hwf.2 q (Array.mem_of_getElem? hrget)
  refine ⟨⟨hwfOut, ?_, fun _ _ _ ↦ rfl⟩, ?_⟩
  · intro w ⟨h0, hsat⟩
    have hother : ∀ r q, r < rows.rows.size → r ≠ j → rows.rows[r]? = some q → q.Holds w := by
      intro r q hr hne hget
      have hget' : (rows.rows.setIfInBounds j q')[r]? = some q := by
        rw [Array.getElem?_setIfInBounds, if_neg (Ne.symm hne)]
        exact hget
      exact hsat q (Array.mem_of_getElem? hget')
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
      exact (heqv w h0 hother).mp hq'H
    · exact hother r q hrlt hrj hrget
  · intro w _ ⟨h0, hrows⟩
    have hother : ∀ r q, r < rows.rows.size → r ≠ j → rows.rows[r]? = some q → q.Holds w :=
      fun _ q _ _ hget ↦ hrows q (Array.mem_of_getElem? hget)
    refine ⟨h0, fun q hq ↦ ?_⟩
    obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
    rw [Array.getElem?_setIfInBounds] at hrget
    split at hrget
    · obtain rfl := Option.some.inj hrget
      exact (heqv w h0 hother).mpr (hrows qj (Array.mem_of_getElem? hqj))
    · exact hrows q (Array.mem_of_getElem? hrget)

/-- Filtering indices `0 .. m` by `drop` produces at most `m` indices matching `drop i = false`. -/
private theorem foldRange_filter_spec (m initCap : ℕ) (drop : ℕ → Bool) :
    let kept := Opt.foldRange 0 m (Array.emptyWithCapacity initCap) fun out i ↦
      if drop i then out else out.push i
    kept.size ≤ m ∧ ∀ i, i ∈ kept ↔ i < m ∧ drop i = false := by
  exact foldRange_induction (n := m) (init := Array.emptyWithCapacity initCap)
    (f := fun out i ↦ if drop i then out else out.push i)
    (P := fun k out ↦ out.size ≤ k ∧ ∀ i, i ∈ out ↔ i < k ∧ drop i = false)
    ⟨by simp, fun i ↦ by simp⟩
    (fun k out _ ⟨hsz, hmem⟩ ↦ by
      split
      · rename_i hdk
        refine ⟨Nat.le_succ_of_le hsz, fun i ↦ ?_⟩
        rw [hmem]
        constructor
        · intro ⟨hlt, hd⟩; exact ⟨Nat.lt_succ_of_lt hlt, hd⟩
        · intro ⟨hlt, hd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
          · exact ⟨hlt', hd⟩
          · rw [hdk] at hd; cases hd
      · rename_i hdk
        have hdk' : drop k = false := Bool.eq_false_iff.mpr hdk
        refine ⟨by rw [Array.size_push]; omega, fun i ↦ ?_⟩
        rw [Array.mem_push, hmem]
        constructor
        · rintro (⟨hlt, hd⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt hlt, hd⟩
          · exact ⟨Nat.lt_succ_self i, hdk'⟩
        · intro ⟨hlt, hd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
          · exact Or.inl ⟨hlt', hd⟩
          · exact Or.inr rfl)

/-- Selecting rows filtered by `drop` preserves `RowsPassWF` and `RowsPassComplete`. -/
private theorem select_filter_wf_complete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    (initCap : ℕ) (drop : ℕ → Bool) :
    let kept := Opt.foldRange 0 rows.rows.size (Array.emptyWithCapacity initCap) fun out i ↦
      if drop i then out else out.push i
    RowsPassWF rows (Opt.Rows.select rows kept) ∧
      RowsPassComplete (fun _ ↦ True) rows (Opt.Rows.select rows kept) := by
  set kept := Opt.foldRange 0 rows.rows.size (Array.emptyWithCapacity initCap) fun out i ↦
    if drop i then out else out.push i
  have hkept := foldRange_filter_spec rows.rows.size initCap drop
  have hwfOut : RowsPassWF rows (Opt.Rows.select rows kept) :=
    ⟨Opt.Rows.select_wf hwf, rfl, fun _ _ ↦ rfl, fun _ hj ↦ hj, le_rfl,
      (Opt.Rows.size_select_le _ _).trans hkept.1⟩
  refine ⟨hwfOut, hwfOut, fun w _ ⟨h0, hrows⟩ ↦ ⟨h0, fun q hq ↦ ?_⟩⟩
  rw [Opt.Rows.mem_select] at hq
  obtain ⟨r, _, hrget⟩ := hq
  exact hrows q (Array.mem_of_getElem? hrget)

/-- `extractSingleWireFactor?` extracts a nonzero coefficient on `target` and matching product. -/
private theorem extractSingleWireFactor?_spec [Fact p.Prime] {target : ℕ}
    {cA cB E : Coefficients p} {k : ZMod p}
    (h : Opt.Inline.extractSingleWireFactor? target cA cB = some (k, E)) :
    k ≠ 0 ∧ ∀ w : ℕ → ZMod p, termsValue w cA * termsValue w cB = (k * w target) * termsValue w E := by
  unfold Opt.Inline.extractSingleWireFactor? at h
  cases cA with
  | nil =>
    dsimp only at h
    cases cB with
    | nil => cases h
    | cons b restB =>
      cases restB with
      | nil =>
        rcases b with ⟨w0, k0⟩
        dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨fun hz ↦ hc.2 (by rw [hz, ZMod.val_zero]), fun w ↦ ?_⟩
          rw [hc.1]
          simp [termsValue]
        · cases h
      | cons _ _ => cases h
  | cons a restA =>
    cases restA with
    | nil =>
      rcases a with ⟨w0, k0⟩
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨fun hz ↦ hc.2 (by rw [hz, ZMod.val_zero]), fun w ↦ ?_⟩
        rw [hc.1]
        simp [termsValue]
      · cases cB with
        | nil => cases h
        | cons b restB =>
          cases restB with
          | nil =>
            rcases b with ⟨w2, k2⟩
            dsimp only at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              refine ⟨fun hz ↦ hc.2 (by rw [hz, ZMod.val_zero]), fun w ↦ ?_⟩
              rw [hc.1, mul_comm]
              simp [termsValue]
            · cases h
          | cons _ _ => cases h
    | cons a2 restA2 =>
      dsimp only at h
      cases cB with
      | nil => cases h
      | cons b restB =>
        cases restB with
        | nil =>
          rcases b with ⟨w0, k0⟩
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            refine ⟨fun hz ↦ hc.2 (by rw [hz, ZMod.val_zero]), fun w ↦ ?_⟩
            rw [hc.1, mul_comm]
            simp [termsValue]
          · cases h
        | cons _ _ => cases h

/-- A nonempty list stays nonempty after `Opt.monic`. -/
private theorem monic_fst_ne_nil [Fact p.Prime] {κ : Type} {a : List (κ × ZMod p)} (ha : a ≠ []) :
    (Opt.monic a).1 ≠ [] := by
  cases a with
  | nil => exact absurd rfl ha
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    unfold Opt.monic
    dsimp only
    split <;> simp

/-- Matching a nonempty zero linear form's monic key forces `evalCoeffs w side = 0`. -/
private theorem evalCoeffs_eq_zero_of_monic_key_eq [Fact p.Prime] {w : ℕ → ZMod p}
    {Lc side : Coefficients p} (hne : Lc.isEmpty = false) (hLc : termsValue w Lc = 0)
    (hkey : Opt.key (Opt.monic (Opt.canonical side)).1 = Opt.key (Opt.monic Lc).1) :
    evalCoeffs w side = 0 := by
  have hmeq : (Opt.monic (Opt.canonical side)).1 = (Opt.monic Lc).1 := by
    rw [← unkey_key (Opt.monic (Opt.canonical side)).1, ← unkey_key (Opt.monic Lc).1, hkey]
  have hLcNe : Lc ≠ [] := by
    cases Lc with
    | nil => simp at hne
    | cons _ _ => simp
  have hmNe : (Opt.monic (Opt.canonical side)).1 ≠ [] := by
    rw [hmeq]
    exact monic_fst_ne_nil hLcNe
  have huNe : (Opt.monic (Opt.canonical side)).2 ≠ 0 :=
    monic_snd_ne_zero fun t ht ↦ ne_zero_of_mem_canonical t ht
  have hmul : (Opt.monic (Opt.canonical side)).2 * termsValue w (Opt.canonical side) = 0 := by
    rw [← termsValue_monic, hmeq, termsValue_monic, hLc, mul_zero]
  have htc : termsValue w (Opt.canonical side) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left huNe
  rw [evalCoeffs_eq_termsValue, ← termsValue_canonical]
  exact htc

/-- The unit constant form `[(0, 1)]` is canonical over any positive wire count. -/
private theorem canonicalOver_one [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    CanonicalOver n [(0, (1 : ZMod p))] := by
  refine ⟨List.pairwise_singleton _ _, fun t ht ↦ ?_⟩
  simp only [List.mem_singleton] at ht
  subst ht
  exact ⟨hn, one_ne_zero⟩

/-! ### Atomic step 3 (`applyZeroFactorRewrite`) -/

/-- `applyZeroFactorRewrite` is sound and complete with the identity witness lift. -/
theorem applyZeroFactorRewrite_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j r : ℕ} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyZeroFactorRewrite rows j r = some out) :
    RowsPassEquiv rows out id := by
  unfold Opt.Inline.applyZeroFactorRewrite at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      bne_eq_false_iff_eq, not_or, not_not] at hcond
    have hnwPos : 0 < rows.numWires := hcond.1
    have hrj : r ≠ j := hcond.2
    cases hqj : rows.rows[j]? with
    | none => rw [hqj] at h; cases h
    | some qj =>
      cases hqr : rows.rows[r]? with
      | none => rw [hqj, hqr] at h; cases h
      | some qr =>
        rw [hqj, hqr] at h
        dsimp only at h
        cases hlin : Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
        | none => rw [hlin] at h; cases h
        | some Lr =>
          rw [hlin] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i hne
            have hne' : (Opt.canonical Lr).isEmpty = false := Bool.eq_false_iff.mpr hne
            split at h
            · rename_i hok
              obtain rfl := Option.some.inj h
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
              have hq'Can : CanonicalOver rows.numWires (Opt.canonical qj.C) ∧
                  CanonicalOver rows.numWires [(0, (1 : ZMod p))] ∧
                  CanonicalOver rows.numWires ([] : Coefficients p) :=
                ⟨isCanonicalOver_iff.mp hok.2, canonicalOver_one hnwPos,
                  ⟨List.Pairwise.nil, fun _ hm ↦ by cases hm⟩⟩
              refine setIfInBounds_soundComplete hwf hqj hq'Can fun w h0 hother ↦ ?_
              have hrlt : r < rows.rows.size := (Array.getElem?_eq_some_iff.mp hqr).1
              have hqrH : qr.Holds w := hother r qr hrlt hrj hqr
              have hLc : termsValue w (Opt.canonical Lr) = 0 := by
                rw [termsValue_canonical, termsValue_linearForm? h0 hlin,
                  termsValue_canonical, termsValue_canonical,
                  ← evalCoeffs_eq_termsValue, ← evalCoeffs_eq_termsValue,
                  ← evalCoeffs_eq_termsValue, hqrH, sub_self]
              have hprod0 : evalCoeffs w qj.A * evalCoeffs w qj.B = 0 := by
                rcases hok.1 with hA | hB
                · rw [evalCoeffs_eq_zero_of_monic_key_eq hne' hLc hA, zero_mul]
                · rw [evalCoeffs_eq_zero_of_monic_key_eq hne' hLc hB, mul_zero]
              have hcEval : evalCoeffs w (Opt.canonical qj.C) = evalCoeffs w qj.C := by
                rw [evalCoeffs_eq_termsValue, termsValue_canonical, ← evalCoeffs_eq_termsValue]
              simp only [NormalQuadratic.Holds, hprod0, evalCoeffs, h0, mul_one, add_zero, hcEval]
              exact eq_comm
            · cases h

/-! ### Atomic step 4 (`applyModLinearRewrite`) -/

/-- `applyModLinearRewrite` is sound and complete with the identity witness lift. -/
theorem applyModLinearRewrite_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j r : ℕ} {M : Opt.Poly4 p} {q' : NormalQuadratic p} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyModLinearRewrite rows j r M q' = some out) :
    RowsPassEquiv rows out id := by
  unfold Opt.Inline.applyModLinearRewrite at h
  split at h
  · cases h
  · rename_i hrj
    have hrj' : r ≠ j := fun e ↦ hrj (beq_iff_eq.mpr e)
    cases hqj : rows.rows[j]? with
    | none => rw [hqj] at h; cases h
    | some qj =>
      cases hqr : rows.rows[r]? with
      | none => rw [hqj, hqr] at h; cases h
      | some qr =>
        rw [hqj, hqr] at h
        dsimp only at h
        cases hlin : Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
        | none => rw [hlin] at h; cases h
        | some Lr =>
          rw [hlin] at h
          dsimp only at h
          split at h
          · rename_i hok
            obtain rfl := Option.some.inj h
            simp only [Bool.and_eq_true] at hok
            have hq'Can : CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
                CanonicalOver rows.numWires q'.C :=
              ⟨isCanonicalOver_iff.mp hok.1.1.1.2, isCanonicalOver_iff.mp hok.1.1.2,
                isCanonicalOver_iff.mp hok.1.2⟩
            refine setIfInBounds_soundComplete hwf hqj hq'Can fun w h0 hother ↦ ?_
            have hrlt : r < rows.rows.size := (Array.getElem?_eq_some_iff.mp hqr).1
            have hqrH : qr.Holds w := hother r qr hrlt hrj' hqr
            have hfr : Opt.Poly4.eval w (Opt.Poly4.ofCoeffs (Opt.canonical Lr)) = 0 := by
              rw [eval_poly4_ofCoeffs h0, evalCoeffs_eq_termsValue, termsValue_canonical,
                termsValue_linearForm? h0 hlin, termsValue_canonical, termsValue_canonical,
                ← evalCoeffs_eq_termsValue, ← evalCoeffs_eq_termsValue,
                ← evalCoeffs_eq_termsValue, hqrH, sub_self]
            have hdiff : Opt.Poly4.eval w (Opt.Poly4.sub (Opt.Poly4.ofQuadratic q')
                (Opt.Poly4.sub (Opt.Poly4.ofQuadratic qj)
                  (Opt.Poly4.mulRaw M (Opt.Poly4.ofCoeffs (Opt.canonical Lr))))) = 0 := by
              rw [List.isEmpty_iff.mp hok.2]; rfl
            rw [eval_poly4_sub, eval_poly4_sub, eval_poly4_mulRaw, hfr, mul_zero, sub_zero,
              sub_eq_zero] at hdiff
            rw [holds_iff_eval_ofQuadratic_eq_zero h0, holds_iff_eval_ofQuadratic_eq_zero h0, hdiff]
          · cases h

/-! ### Atomic step 5 (`applyDeadZeroFactor`) -/

/-- `applyDeadZeroFactor` is sound and complete via `BackStep.zeroWire v`. -/
theorem applyDeadZeroFactor_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {d v : ℕ} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyDeadZeroFactor rows d v = some out) :
    RowsPassEquiv rows out (Opt.Inline.BackStep.zeroWire v).apply := by
  unfold Opt.Inline.applyDeadZeroFactor at h
  split at h
  · cases h
  · rename_i hv
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
      not_not] at hv
    obtain ⟨hvIn, hvW⟩ := hv
    cases hqd : rows.rows[d]? with
    | none => rw [hqd] at h; cases h
    | some qd =>
      rw [hqd] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hzC
        have hzC' : Opt.isZeroForm (Opt.canonical qd.C) = true := by simpa using hzC
        cases hex : Opt.Inline.extractSingleWireFactor? v (Opt.canonical qd.A) (Opt.canonical qd.B) with
        | none => rw [hex] at h; cases h
        | some pr =>
          rcases pr with ⟨k, E⟩
          rw [hex] at h
          dsimp only at h
          split at h
          · cases h
          · set m := rows.rows.size
            set okUnused := Opt.foldRange 0 m true fun ok i ↦
              if !ok || i == d then ok
              else match rows.rows[i]? with
                | some qi => !Opt.Inline.rowMentions v qi
                | none => false
            cases hokU : okUnused with
            | false =>
              change (if (!okUnused) = true then none else _) = some out at h
              rw [hokU] at h
              cases h
            | true =>
              change (if (!okUnused) = true then none else _) = some out at h
              rw [hokU] at h
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hunused : ∀ i < m, i ≠ d → ∀ qi, rows.rows[i]? = some qi →
                  Opt.Inline.rowMentions v qi = false := by
                have hf := foldRange_induction (n := m) (init := true)
                  (f := fun ok i ↦
                    if !ok || i == d then ok
                    else match rows.rows[i]? with
                      | some qi => !Opt.Inline.rowMentions v qi
                      | none => false)
                  (P := fun k acc ↦ acc = true → ∀ i < k, i ≠ d → ∀ qi, rows.rows[i]? = some qi →
                    Opt.Inline.rowMentions v qi = false)
                  (fun _ i hi ↦ absurd hi (Nat.not_lt_zero i))
                  (fun k acc _ ih hnext i hi hid qi hqi ↦ by
                    by_cases hacc : acc = true
                    · subst hacc
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                      · exact ih rfl i hlt hid qi hqi
                      · have hkd : (i == d) = false := beq_false_of_ne hid
                        rw [Bool.not_true, Bool.false_or, hkd, if_neg (by decide), hqi] at hnext
                        simpa using hnext
                    · have hf : acc = false := Bool.eq_false_iff.mpr hacc
                      subst hf
                      rw [Bool.not_false, Bool.true_or, if_pos rfl] at hnext
                      cases hnext)
                exact hf hokU
              set kept := Opt.foldRange 0 m (Array.emptyWithCapacity (m - 1)) fun out i ↦
                if i == d then out else out.push i
              obtain ⟨hwfOut, hcompOut⟩ := select_filter_wf_complete hwf (m - 1) (· == d)
              have hkept := foldRange_filter_spec m (m - 1) (· == d)
              refine ⟨⟨hwfOut, ?_, fun w i hi ↦ ?_⟩, hcompOut.complete⟩
              · intro w ⟨h0, hsat⟩
                have hv0 : 0 ≠ v := by omega
                have hw'0 : (Opt.Inline.BackStep.zeroWire v).apply w 0 = 1 := by
                  simp [Opt.Inline.BackStep.apply, Function.update_of_ne hv0, h0]
                refine ⟨hw'0, fun q hq ↦ ?_⟩
                obtain ⟨i, higet⟩ := Array.mem_iff_getElem?.mp hq
                have him : i < m := (Array.getElem?_eq_some_iff.mp higet).1
                by_cases hid : i = d
                · subst hid
                  rw [hqd, Option.some.injEq] at higet
                  subst higet
                  have ⟨_, hfac⟩ := extractSingleWireFactor?_spec hex
                  have hC0 : evalCoeffs (Function.update w v 0) qd.C = 0 := by
                    rw [evalCoeffs_eq_termsValue, ← termsValue_canonical]
                    exact termsValue_of_isZeroForm _ hzC'
                  show qd.Holds (Function.update w v 0)
                  rw [NormalQuadratic.Holds, hC0, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
                    ← termsValue_canonical (a := qd.A), ← termsValue_canonical (a := qd.B),
                    hfac, Function.update_self, mul_zero, zero_mul]
                · have hmem : q ∈ (Opt.Rows.select rows kept).1.rows := by
                    rw [Opt.Rows.mem_select]
                    exact ⟨i, (hkept.2 i).mpr ⟨him, beq_false_of_ne hid⟩, higet⟩
                  have hqiH : q.Holds w := hsat q hmem
                  have hm := hunused i him hid q higet
                  exact (holds_update_of_rowMentions_false hm w 0).mpr hqiH
              · simp [Opt.Inline.BackStep.apply, Function.update_of_ne (show i ≠ v by omega)]

/-! ### Atomic step 6 (`applyDeadFreeRow`) -/

/-- `applyDeadFreeRow` is sound and complete via `BackStep.freeRow v qd`. -/
theorem applyDeadFreeRow_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {d v : ℕ} {out : Opt.Rows p × Opt.RowsOrigin} {qd : NormalQuadratic p}
    (h : Opt.Inline.applyDeadFreeRow rows d v = some (out, qd)) :
    RowsPassEquiv rows out (Opt.Inline.BackStep.freeRow v qd).apply := by
  unfold Opt.Inline.applyDeadFreeRow at h
  split at h
  · cases h
  · rename_i hv
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
      not_not] at hv
    obtain ⟨hvIn, hvW⟩ := hv
    cases hqd : rows.rows[d]? with
    | none => rw [hqd] at h; cases h
    | some qd0 =>
      rw [hqd] at h
      dsimp only at h
      set cA := Opt.canonical qd0.A
      set cB := Opt.canonical qd0.B
      set okFree :=
        match Opt.linearForm? cA cB qd0.C with
        | some L => (Opt.canonical L).any fun (i, c) ↦ i == v && c.val != 0
        | none =>
          (Opt.canonical qd0.C).any (fun (i, c) ↦ i == v && c.val != 0) &&
          !(cA.any (·.1 == v)) && !(cB.any (·.1 == v))
      cases hokF : okFree with
      | false =>
        change (if (!okFree) = true then none else _) = some (out, qd) at h
        rw [hokF] at h
        cases h
      | true =>
        change (if (!okFree) = true then none else _) = some (out, qd) at h
        rw [hokF] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        set m := rows.rows.size
        set okUnused := Opt.foldRange 0 m true fun ok i ↦
          if !ok || i == d then ok
          else match rows.rows[i]? with
            | some qi => !Opt.Inline.rowMentions v qi
            | none => false
        cases hokU : okUnused with
        | false =>
          change (if (!okUnused) = true then none else _) = some (out, qd) at h
          rw [hokU] at h
          cases h
        | true =>
          change (if (!okUnused) = true then none else _) = some (out, qd) at h
          rw [hokU] at h
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv0 : 0 ≠ v := by omega
          have haff : ∃ s : ZMod p, s ≠ 0 ∧ ∀ w : ℕ → ZMod p, w 0 = 1 → ∀ x,
              (evalCoeffs (Function.update w v x) qd0.A * evalCoeffs (Function.update w v x) qd0.B -
                evalCoeffs (Function.update w v x) qd0.C) =
              (evalCoeffs (Function.update w v 0) qd0.A * evalCoeffs (Function.update w v 0) qd0.B -
                evalCoeffs (Function.update w v 0) qd0.C) + s * x := by
            cases hlin : Opt.linearForm? cA cB qd0.C with
            | some L =>
              have hany : (Opt.canonical L).any (fun (i, c) ↦ i == v && c.val != 0) = true := by
                simpa [okFree, hlin] using hokF
              obtain ⟨⟨i, c⟩, hmem, hc⟩ := List.any_eq_true.mp hany
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
              obtain ⟨rfl, hcNe⟩ := hc
              refine ⟨c, fun hz ↦ hcNe (by rw [hz, ZMod.val_zero]), fun w h0 x ↦ ?_⟩
              have key : ∀ y : ZMod p,
                  evalCoeffs (Function.update w i y) qd0.A *
                    evalCoeffs (Function.update w i y) qd0.B -
                    evalCoeffs (Function.update w i y) qd0.C =
                  termsValue (Function.update w i y) (Opt.canonical L) := by
                intro y
                have h0' : Function.update w i y 0 = 1 := by
                  rw [Function.update_of_ne hv0, h0]
                rw [termsValue_canonical, termsValue_linearForm? h0' hlin,
                  termsValue_canonical, termsValue_canonical,
                  evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue]
              rw [key, key, termsValue_update _ _ (sortedCoeffs_canonical L) hmem]
            | none =>
              have hquad : ((Opt.canonical qd0.C).any (fun (i, c) ↦ i == v && c.val != 0) &&
                  !(cA.any (·.1 == v)) && !(cB.any (·.1 == v))) = true := by
                simpa [okFree, hlin] using hokF
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hquad
              obtain ⟨⟨hany, hnotA⟩, hnotB⟩ := hquad
              obtain ⟨⟨i, c⟩, hmem, hc⟩ := List.any_eq_true.mp hany
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
              obtain ⟨rfl, hcNe⟩ := hc
              refine ⟨-c, neg_ne_zero.mpr (fun hz ↦ hcNe (by rw [hz, ZMod.val_zero])), fun w _ x ↦ ?_⟩
              have e : ∀ f : ℕ → ZMod p,
                  evalCoeffs f qd0.A * evalCoeffs f qd0.B - evalCoeffs f qd0.C =
                  termsValue f cA * termsValue f cB - termsValue f (Opt.canonical qd0.C) := by
                intro f
                simp only [cA, cB, evalCoeffs_eq_termsValue, termsValue_canonical]
              rw [e, e, termsValue_update_of_not_mem _ _ hnotA, termsValue_update_of_not_mem _ _ hnotA,
                termsValue_update_of_not_mem _ _ hnotB, termsValue_update_of_not_mem _ _ hnotB,
                termsValue_update _ _ (sortedCoeffs_canonical qd0.C) hmem]
              ring
          have hunused : ∀ i < m, i ≠ d → ∀ qi, rows.rows[i]? = some qi →
              Opt.Inline.rowMentions v qi = false := by
            have hf := foldRange_induction (n := m) (init := true)
              (f := fun ok i ↦
                if !ok || i == d then ok
                else match rows.rows[i]? with
                  | some qi => !Opt.Inline.rowMentions v qi
                  | none => false)
              (P := fun k acc ↦ acc = true → ∀ i < k, i ≠ d → ∀ qi, rows.rows[i]? = some qi →
                Opt.Inline.rowMentions v qi = false)
              (fun _ i hi ↦ absurd hi (Nat.not_lt_zero i))
              (fun k acc _ ih hnext i hi hid qi hqi ↦ by
                by_cases hacc : acc = true
                · subst hacc
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                  · exact ih rfl i hlt hid qi hqi
                  · have hkd : (i == d) = false := beq_false_of_ne hid
                    rw [Bool.not_true, Bool.false_or, hkd, if_neg (by decide), hqi] at hnext
                    simpa using hnext
                · have hf : acc = false := Bool.eq_false_iff.mpr hacc
                  subst hf
                  rw [Bool.not_false, Bool.true_or, if_pos rfl] at hnext
                  cases hnext)
            exact hf hokU
          set kept := Opt.foldRange 0 m (Array.emptyWithCapacity (m - 1)) fun out i ↦
            if i == d then out else out.push i
          obtain ⟨hwfOut, hcompOut⟩ := select_filter_wf_complete hwf (m - 1) (· == d)
          have hkept := foldRange_filter_spec m (m - 1) (· == d)
          refine ⟨⟨hwfOut, ?_, fun w i hi ↦ ?_⟩, hcompOut.complete⟩
          · intro w ⟨h0, hsat⟩
            have hw'0 : (Opt.Inline.BackStep.freeRow v qd0).apply w 0 = 1 := by
              simp [Opt.Inline.BackStep.apply, Function.update_of_ne hv0, h0]
            refine ⟨hw'0, fun q hq ↦ ?_⟩
            obtain ⟨i, higet⟩ := Array.mem_iff_getElem?.mp hq
            have him : i < m := (Array.getElem?_eq_some_iff.mp higet).1
            by_cases hid : i = d
            · subst hid
              rw [hqd, Option.some.injEq] at higet
              subst higet
              obtain ⟨s, hsNe, hsEq⟩ := haff
              set valAt : ZMod p → ZMod p := fun x ↦
                evalCoeffs (Function.update w v x) qd0.A * evalCoeffs (Function.update w v x) qd0.B -
                  evalCoeffs (Function.update w v x) qd0.C
              have hval1 : valAt 1 = valAt 0 + s := by
                simpa [valAt, mul_one] using hsEq w h0 1
              have hden : valAt 0 - valAt 1 = -s := by rw [hval1]; ring
              have hdenNe : valAt 0 - valAt 1 ≠ 0 := by rw [hden]; exact neg_ne_zero.mpr hsNe
              have hinv : Opt.inv (valAt 0 - valAt 1) * (valAt 0 - valAt 1) = 1 :=
                inv_mul_self_of_ne_zero hdenNe
              have hvalSol : valAt (valAt 0 * Opt.inv (valAt 0 - valAt 1)) = 0 := by
                have hstep := hsEq w h0 (valAt 0 * Opt.inv (valAt 0 - valAt 1))
                change valAt (valAt 0 * Opt.inv (valAt 0 - valAt 1)) =
                  valAt 0 + s * (valAt 0 * Opt.inv (valAt 0 - valAt 1)) at hstep
                rw [hstep, hden]
                rw [hden] at hinv
                linear_combination -valAt 0 * hinv
              exact sub_eq_zero.mp hvalSol
            · have hmem : q ∈ (Opt.Rows.select rows kept).1.rows := by
                rw [Opt.Rows.mem_select]
                exact ⟨i, (hkept.2 i).mpr ⟨him, beq_false_of_ne hid⟩, higet⟩
              have hqiH : q.Holds w := hsat q hmem
              have hm := hunused i him hid q higet
              exact (holds_update_of_rowMentions_false hm w _).mpr hqiH
          · simp [Opt.Inline.BackStep.apply, Function.update_of_ne (show i ≠ v by omega)]

/-! ### Atomic step 6b (`applyDistributiveInline`) -/

/-- A nonzero wire coefficient returned by `coeffOfWire` appears in the linear form. -/
private theorem mem_of_coeffOfWire_ne_zero [Fact p.Prime] {a : Coefficients p} {y : ℕ} {c : ZMod p}
    (hc : Opt.Inline.coeffOfWire a y = c) (hne : c.val ≠ 0) : (y, c) ∈ a := by
  unfold Opt.Inline.coeffOfWire at hc
  cases hf : a.find? (·.1 == y) with
  | none =>
    rw [hf] at hc
    subst hc
    exact absurd ZMod.val_zero hne
  | some t =>
    rw [hf] at hc
    obtain ⟨i, d⟩ := t
    dsimp only at hc
    subst hc
    have hmem := List.mem_of_find?_eq_some hf
    have heq : i = y := beq_iff_eq.mp (by simpa using List.find?_some hf)
    subst heq
    exact hmem

/-- `checkQuadFactorPair` implies the homogeneous bilinear sum identity on every wire assignment. -/
private theorem checkQuadFactorPair_spec [Fact p.Prime] (w : ℕ → ZMod p)
    {scale_d : ZMod p} {A'_h B'_h X₁ C₁ X₂ C₂ : Coefficients p}
    (hu₁ : (Opt.monic X₁).2 ≠ 0) (hu₂ : (Opt.monic X₂).2 ≠ 0)
    (hchk : Opt.Inline.checkQuadFactorPair scale_d A'_h B'_h
      (Opt.monic X₁).1 (Opt.monic X₂).1 (Opt.monic X₁).2 (Opt.monic X₂).2 C₁ C₂ = true) :
    evalCoeffs w A'_h * evalCoeffs w B'_h =
      evalCoeffs w X₁ * evalCoeffs w C₁ + scale_d * (evalCoeffs w X₂ * evalCoeffs w C₂) := by
  unfold Opt.Inline.checkQuadFactorPair at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  · rename_i hokF
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hokF
    have hFeq : (Opt.monic X₁).1 = (Opt.monic X₂).1 :=
      eq_of_coeffsEq (Bool.eq_true_of_not_eq_false hokF.2)
    set G := Opt.canonical
      (Opt.scaled (Opt.inv (Opt.monic X₁).2) C₁ ++
        Opt.scaled (scale_d * Opt.inv (Opt.monic X₂).2) C₂)
    have hFG : evalCoeffs w (Opt.monic X₁).1 * evalCoeffs w G =
        evalCoeffs w X₁ * evalCoeffs w C₁ + scale_d * (evalCoeffs w X₂ * evalCoeffs w C₂) := by
      have hm₁ := termsValue_monic w X₁
      have hm₂ := termsValue_monic w X₂
      have hi₁ := inv_mul_self_of_ne_zero hu₁
      have hi₂ := inv_mul_self_of_ne_zero hu₂
      simp only [G, evalCoeffs_eq_termsValue, termsValue_canonical, termsValue_append,
        termsValue_scaled]
      rw [mul_add]
      have h1 : termsValue w (Opt.monic X₁).1 * (Opt.inv (Opt.monic X₁).2 * termsValue w C₁) =
          termsValue w X₁ * termsValue w C₁ := by
        rw [hm₁]
        linear_combination termsValue w X₁ * termsValue w C₁ * hi₁
      have h2 : termsValue w (Opt.monic X₁).1 *
            (scale_d * Opt.inv (Opt.monic X₂).2 * termsValue w C₂) =
          scale_d * (termsValue w X₂ * termsValue w C₂) := by
        rw [hFeq, hm₂]
        linear_combination scale_d * termsValue w X₂ * termsValue w C₂ * hi₂
      rw [h1, h2]
    split at hchk
    · rename_i hGempty
      have hGnil : G = [] := List.isEmpty_iff.mp hGempty
      have hG0 : evalCoeffs w G = 0 := by rw [hGnil]; rfl
      rw [hG0, mul_zero] at hFG
      rw [← hFG]
      rcases Bool.or_eq_true_iff.mp hchk with hA | hB
      · rw [List.isEmpty_iff.mp hA]; simp [evalCoeffs]
      · rw [List.isEmpty_iff.mp hB]; simp [evalCoeffs]
    · rw [← hFG]
      rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
      · obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp h1
        rw [eq_of_coeffsEq hA, eq_of_coeffsEq hB]
      · obtain ⟨hB, hA⟩ := Bool.and_eq_true_iff.mp h2
        rw [eq_of_coeffsEq hB, eq_of_coeffsEq hA, mul_comm]

/-- `applyDistributiveInline` is sound and complete via `BackStep.freeRow y qd`. -/
theorem applyDistributiveInline_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {y d j : ℕ} {q' qd : NormalQuadratic p} {out : Opt.Rows p × Opt.RowsOrigin}
    (hqd : rows.rows[d]? = some qd)
    (h : Opt.Inline.applyDistributiveInline rows y d j q' = some out) :
    RowsPassEquiv rows out (Opt.Inline.BackStep.freeRow y qd).apply := by
  unfold Opt.Inline.applyDistributiveInline at h
  dsimp only at h
  set m := rows.rows.size
  split at h
  · cases h
  · rename_i hbounds
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      bne_eq_false_iff_eq, not_or, not_not] at hbounds
    obtain ⟨⟨⟨⟨hdlt, hjlt⟩, hdj⟩, hyIn⟩, hyW⟩ := hbounds
    rw [hqd] at h
    cases hqj : rows.rows[j]? with
    | none => rw [hqj] at h; cases h
    | some qj =>
      rw [hqj] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hq'
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hq'
        obtain ⟨⟨⟨hq'A, hq'B⟩, hq'C⟩, hq'NoY⟩ := hq'
        have hq'Can : CanonicalOver rows.numWires q'.A ∧ CanonicalOver rows.numWires q'.B ∧
            CanonicalOver rows.numWires q'.C :=
          ⟨isCanonicalOver_iff.mp (Bool.eq_true_of_not_eq_false hq'A),
            isCanonicalOver_iff.mp (Bool.eq_true_of_not_eq_false hq'B),
            isCanonicalOver_iff.mp (Bool.eq_true_of_not_eq_false hq'C)⟩
        have hq'NotM : Opt.Inline.rowMentions y q' = false := by
          simpa using hq'NoY
        split at h
        · cases h
        · rename_i hnotMul
          simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, not_or, not_exists,
            not_and] at hnotMul
          obtain ⟨⟨⟨hnotAd, hnotBd⟩, hnotAj⟩, hnotBj⟩ := hnotMul
          set okUnused := Opt.foldRange 0 m true fun ok i ↦
            if !ok || i == d || i == j then ok
            else match rows.rows[i]? with
              | some qi => !Opt.Inline.rowMentions y qi
              | none => false
          cases hokU : okUnused with
          | false =>
            change (if (!okUnused) = true then none else _) = some out at h
            rw [hokU] at h; cases h
          | true =>
            change (if (!okUnused) = true then none else _) = some out at h
            rw [hokU] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            set cAd := Opt.canonical qd.A
            set cBd := Opt.canonical qd.B
            set cCd := Opt.canonical qd.C
            set cAj := Opt.canonical qj.A
            set cBj := Opt.canonical qj.B
            set cCj := Opt.canonical qj.C
            set c_y := Opt.Inline.coeffOfWire cCd y
            set d_y := Opt.Inline.coeffOfWire cCj y
            split at h
            · cases h
            · rename_i hcdNe
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                not_or] at hcdNe
              obtain ⟨hcyValNe, _⟩ := hcdNe
              have hcyMem : (y, c_y) ∈ cCd := mem_of_coeffOfWire_ne_zero rfl hcyValNe
              have hcyNe : c_y ≠ 0 := fun hz ↦ hcyValNe (by rw [hz, ZMod.val_zero])
              set scale_d := -(d_y * Opt.inv c_y)
              set L_qd := Opt.quadRHS (Opt.splitConst cAd).1 (Opt.splitConst cAd).2
                (Opt.splitConst cBd).1 (Opt.splitConst cBd).2 cCd
              set L_qj := Opt.quadRHS (Opt.splitConst cAj).1 (Opt.splitConst cAj).2
                (Opt.splitConst cBj).1 (Opt.splitConst cBj).2 cCj
              set L_q' := Opt.quadRHS (Opt.splitConst q'.A).1 (Opt.splitConst q'.A).2
                (Opt.splitConst q'.B).1 (Opt.splitConst q'.B).2 q'.C
              split at h
              · cases h
              · rename_i hAff
                have hAffNil :
                    Opt.canonical (L_q' ++ Opt.negated (L_qj ++ Opt.scaled scale_d L_qd)) = [] :=
                  List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false (by simpa [Bool.not_eq_true'] using hAff))
                have hAffEq : ∀ w : ℕ → ZMod p,
                    evalCoeffs w L_q' = evalCoeffs w L_qj + scale_d * evalCoeffs w L_qd := by
                  intro w
                  have h0 : evalCoeffs w
                      (Opt.canonical (L_q' ++ Opt.negated (L_qj ++ Opt.scaled scale_d L_qd))) = 0 := by
                    rw [hAffNil]; rfl
                  simp only [evalCoeffs_eq_termsValue, termsValue_canonical, termsValue_append,
                    termsValue_negated, termsValue_scaled] at h0 ⊢
                  linear_combination h0
                split at h
                · cases h
                · rename_i huNe
                  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                    not_or] at huNe
                  have huAj : (Opt.monic (Opt.splitConst cAj).2).2 ≠ 0 :=
                    fun hz ↦ huNe.1.1.1 (by rw [hz, ZMod.val_zero])
                  have huBj : (Opt.monic (Opt.splitConst cBj).2).2 ≠ 0 :=
                    fun hz ↦ huNe.1.1.2 (by rw [hz, ZMod.val_zero])
                  have huAd : (Opt.monic (Opt.splitConst cAd).2).2 ≠ 0 :=
                    fun hz ↦ huNe.1.2 (by rw [hz, ZMod.val_zero])
                  have huBd : (Opt.monic (Opt.splitConst cBd).2).2 ≠ 0 :=
                    fun hz ↦ huNe.2 (by rw [hz, ZMod.val_zero])
                  split at h
                  · cases h
                  · rename_i hokQ
                    simp only [Bool.not_eq_true'] at hokQ
                    have hokQ' := Bool.eq_true_of_not_eq_false hokQ
                    obtain rfl := Option.some.inj h
                    have hQuadEq : ∀ w : ℕ → ZMod p,
                        evalCoeffs w (Opt.splitConst q'.A).2 * evalCoeffs w (Opt.splitConst q'.B).2 =
                        evalCoeffs w (Opt.splitConst cAj).2 * evalCoeffs w (Opt.splitConst cBj).2 +
                          scale_d * (evalCoeffs w (Opt.splitConst cAd).2 *
                            evalCoeffs w (Opt.splitConst cBd).2) := by
                      intro w
                      rcases Bool.or_eq_true_iff.mp hokQ' with h123 | h4
                      · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
                        · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                          · exact checkQuadFactorPair_spec w huAj huAd h1
                          · rw [checkQuadFactorPair_spec w huAj huBd h2]; ring
                        · rw [checkQuadFactorPair_spec w huBj huAd h3]; ring
                      · rw [checkQuadFactorPair_spec w huBj huBd h4]; ring
                    have hRowId : ∀ w : ℕ → ZMod p, w 0 = 1 →
                        (evalCoeffs w q'.A * evalCoeffs w q'.B - evalCoeffs w q'.C) =
                        (evalCoeffs w qj.A * evalCoeffs w qj.B - evalCoeffs w qj.C) +
                          scale_d * (evalCoeffs w qd.A * evalCoeffs w qd.B - evalCoeffs w qd.C) := by
                      intro w h0
                      have hr' : evalCoeffs w q'.A * evalCoeffs w q'.B - evalCoeffs w q'.C =
                          evalCoeffs w (Opt.splitConst q'.A).2 * evalCoeffs w (Opt.splitConst q'.B).2 -
                            evalCoeffs w L_q' := by
                        simp only [L_q', evalCoeffs_eq_termsValue, termsValue_quadRHS h0,
                          termsValue_splitConst h0 q'.A, termsValue_splitConst h0 q'.B]
                        ring
                      have hrj : evalCoeffs w qj.A * evalCoeffs w qj.B - evalCoeffs w qj.C =
                          evalCoeffs w (Opt.splitConst cAj).2 * evalCoeffs w (Opt.splitConst cBj).2 -
                            evalCoeffs w L_qj := by
                        have hc : evalCoeffs w qj.A = evalCoeffs w cAj ∧
                            evalCoeffs w qj.B = evalCoeffs w cBj ∧
                            evalCoeffs w qj.C = evalCoeffs w cCj := by
                          simp [cAj, cBj, cCj, evalCoeffs_eq_termsValue, termsValue_canonical]
                        rw [hc.1, hc.2.1, hc.2.2]
                        simp only [L_qj, evalCoeffs_eq_termsValue, termsValue_quadRHS h0,
                          termsValue_splitConst h0 cAj, termsValue_splitConst h0 cBj]
                        ring
                      have hrd : evalCoeffs w qd.A * evalCoeffs w qd.B - evalCoeffs w qd.C =
                          evalCoeffs w (Opt.splitConst cAd).2 * evalCoeffs w (Opt.splitConst cBd).2 -
                            evalCoeffs w L_qd := by
                        have hc : evalCoeffs w qd.A = evalCoeffs w cAd ∧
                            evalCoeffs w qd.B = evalCoeffs w cBd ∧
                            evalCoeffs w qd.C = evalCoeffs w cCd := by
                          simp [cAd, cBd, cCd, evalCoeffs_eq_termsValue, termsValue_canonical]
                        rw [hc.1, hc.2.1, hc.2.2]
                        simp only [L_qd, evalCoeffs_eq_termsValue, termsValue_quadRHS h0,
                          termsValue_splitConst h0 cAd, termsValue_splitConst h0 cBd]
                        ring
                      rw [hr', hrj, hrd, hQuadEq w, hAffEq w]
                      ring
                    have hunused : ∀ i < m, i ≠ d → i ≠ j → ∀ qi, rows.rows[i]? = some qi →
                        Opt.Inline.rowMentions y qi = false := by
                      have hf := foldRange_induction (n := m) (init := true)
                        (f := fun ok i ↦
                          if !ok || i == d || i == j then ok
                          else match rows.rows[i]? with
                            | some qi => !Opt.Inline.rowMentions y qi
                            | none => false)
                        (P := fun k acc ↦ acc = true → ∀ i < k, i ≠ d → i ≠ j →
                          ∀ qi, rows.rows[i]? = some qi → Opt.Inline.rowMentions y qi = false)
                        (fun _ i hi ↦ absurd hi (Nat.not_lt_zero i))
                        (fun k acc _ ih hnext i hi hid hij qi hqi ↦ by
                          by_cases hacc : acc = true
                          · subst hacc
                            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                            · exact ih rfl i hlt hid hij qi hqi
                            · have hkd : (i == d) = false := beq_false_of_ne hid
                              have hkj : (i == j) = false := beq_false_of_ne hij
                              rw [Bool.not_true, Bool.false_or, hkd, Bool.false_or, hkj,
                                if_neg (by decide), hqi] at hnext
                              simpa using hnext
                          · have hf0 : acc = false := Bool.eq_false_iff.mpr hacc
                            subst hf0
                            rw [Bool.not_false, Bool.true_or, Bool.true_or, if_pos rfl] at hnext
                            cases hnext)
                      exact hf hokU
                    set updated := rows.rows.setIfInBounds j q'
                    set rowsUpd : Opt.Rows p := { rows with rows := updated }
                    set kept := Opt.foldRange 0 m (Array.emptyWithCapacity (m - 1)) fun out i ↦
                      if i == d then out else out.push i
                    have hupdSize : updated.size = m := Array.size_setIfInBounds
                    have hwfUpd : rowsUpd.WF := by
                      refine ⟨hwf.1, fun q hq ↦ ?_⟩
                      obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
                      rw [Array.getElem?_setIfInBounds] at hrget
                      split at hrget
                      · obtain rfl := Option.some.inj hrget
                        exact hq'Can
                      · exact hwf.2 q (Array.mem_of_getElem? hrget)
                    have hkept := foldRange_filter_spec m (m - 1) (· == d)
                    have hwfOut : RowsPassWF rows (Opt.Rows.select rowsUpd kept) :=
                      ⟨Opt.Rows.select_wf hwfUpd, rfl, fun _ _ ↦ rfl, fun _ hj ↦ hj, le_rfl,
                        (Opt.Rows.size_select_le _ _).trans hkept.1⟩
                    have hy0 : 0 ≠ y := by omega
                    refine ⟨⟨hwfOut, ?_, fun w i hi ↦ ?_⟩, ?_⟩
                    · intro w ⟨h0, hsat⟩
                      set w' := (Opt.Inline.BackStep.freeRow y qd).apply w
                      have hw'0 : w' 0 = 1 := by
                        simp [w', Opt.Inline.BackStep.apply, Function.update_of_ne hy0, h0]
                      have hqdH : qd.Holds w' := by
                        have haff : ∀ x : ZMod p,
                            (evalCoeffs (Function.update w y x) qd.A *
                              evalCoeffs (Function.update w y x) qd.B -
                              evalCoeffs (Function.update w y x) qd.C) =
                            (evalCoeffs (Function.update w y 0) qd.A *
                              evalCoeffs (Function.update w y 0) qd.B -
                              evalCoeffs (Function.update w y 0) qd.C) + (-c_y) * x := by
                          intro x
                          have hA1 : evalCoeffs (Function.update w y x) qd.A = evalCoeffs w qd.A :=
                            evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnotAd t ht) _ _
                          have hA0 : evalCoeffs (Function.update w y 0) qd.A = evalCoeffs w qd.A :=
                            evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnotAd t ht) _ _
                          have hB1 : evalCoeffs (Function.update w y x) qd.B = evalCoeffs w qd.B :=
                            evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnotBd t ht) _ _
                          have hB0 : evalCoeffs (Function.update w y 0) qd.B = evalCoeffs w qd.B :=
                            evalCoeffs_congr fun t ht ↦ Function.update_of_ne (hnotBd t ht) _ _
                          rw [hA1, hA0, hB1, hB0]
                          simp only [evalCoeffs_eq_termsValue]
                          rw [← termsValue_canonical (Function.update w y x) qd.C,
                            ← termsValue_canonical (Function.update w y 0) qd.C]
                          change termsValue w qd.A * termsValue w qd.B - termsValue (Function.update w y x) cCd =
                            termsValue w qd.A * termsValue w qd.B - termsValue (Function.update w y 0) cCd + (-c_y) * x
                          rw [termsValue_update _ _ (sortedCoeffs_canonical qd.C) hcyMem]
                          ring
                        set valAt : ZMod p → ZMod p := fun x ↦
                          evalCoeffs (Function.update w y x) qd.A * evalCoeffs (Function.update w y x) qd.B -
                            evalCoeffs (Function.update w y x) qd.C
                        have hval1 : valAt 1 = valAt 0 + (-c_y) := by
                          simpa [valAt, mul_one] using haff 1
                        have hden : valAt 0 - valAt 1 = c_y := by rw [hval1]; ring
                        have hinv : Opt.inv (valAt 0 - valAt 1) * (valAt 0 - valAt 1) = 1 := by
                          rw [hden]; exact inv_mul_self_of_ne_zero hcyNe
                        have hsol : valAt (valAt 0 * Opt.inv (valAt 0 - valAt 1)) = 0 := by
                          have hstep := haff (valAt 0 * Opt.inv (valAt 0 - valAt 1))
                          change valAt (valAt 0 * Opt.inv (valAt 0 - valAt 1)) =
                            valAt 0 + (-c_y) * (valAt 0 * Opt.inv (valAt 0 - valAt 1)) at hstep
                          rw [hstep, hden]
                          rw [hden] at hinv
                          linear_combination -valAt 0 * hinv
                        exact sub_eq_zero.mp hsol
                      have hq'Mem : q' ∈ (Opt.Rows.select rowsUpd kept).1.rows := by
                        rw [Opt.Rows.mem_select]
                        refine ⟨j, (hkept.2 j).mpr ⟨hjlt, beq_false_of_ne (Ne.symm hdj)⟩, ?_⟩
                        simp [rowsUpd, updated, Array.getElem?_setIfInBounds]; exact hjlt
                      have hq'H' : q'.Holds w' :=
                        (holds_update_of_rowMentions_false hq'NotM w _).mpr (hsat q' hq'Mem)
                      refine ⟨hw'0, fun q hq ↦ ?_⟩
                      obtain ⟨i, higet⟩ := Array.mem_iff_getElem?.mp hq
                      have him : i < m := (Array.getElem?_eq_some_iff.mp higet).1
                      by_cases hid : i = d
                      · subst hid
                        rw [hqd, Option.some.injEq] at higet
                        subst higet
                        exact hqdH
                      · by_cases hij : i = j
                        · subst hij
                          rw [hqj, Option.some.injEq] at higet
                          subst higet
                          have hid' := hRowId w' hw'0
                          have hq'0 : evalCoeffs w' q'.A * evalCoeffs w' q'.B - evalCoeffs w' q'.C = 0 :=
                            sub_eq_zero.mpr hq'H'
                          have hqd0 : evalCoeffs w' qd.A * evalCoeffs w' qd.B - evalCoeffs w' qd.C = 0 :=
                            sub_eq_zero.mpr hqdH
                          rw [hq'0, hqd0, mul_zero, add_zero] at hid'
                          exact sub_eq_zero.mp hid'.symm
                        · have hmem : q ∈ (Opt.Rows.select rowsUpd kept).1.rows := by
                            rw [Opt.Rows.mem_select]
                            refine ⟨i, (hkept.2 i).mpr ⟨him, beq_false_of_ne hid⟩, ?_⟩
                            simp [rowsUpd, updated, Ne.symm hij, higet]
                          have hm := hunused i him hid hij q higet
                          exact (holds_update_of_rowMentions_false hm w _).mpr (hsat q hmem)
                    · simp [Opt.Inline.BackStep.apply, Function.update_of_ne (show i ≠ y by omega)]
                    · intro w _ ⟨h0, hrows⟩
                      refine ⟨h0, fun q hq ↦ ?_⟩
                      rw [Opt.Rows.mem_select] at hq
                      obtain ⟨i, _, higet⟩ := hq
                      simp only [rowsUpd, updated, Array.getElem?_setIfInBounds] at higet
                      split at higet
                      · obtain rfl := Option.some.inj higet
                        have hid := hRowId w h0
                        have hqj0 : evalCoeffs w qj.A * evalCoeffs w qj.B - evalCoeffs w qj.C = 0 :=
                          sub_eq_zero.mpr (hrows qj (Array.mem_of_getElem? hqj))
                        have hqd0 : evalCoeffs w qd.A * evalCoeffs w qd.B - evalCoeffs w qd.C = 0 :=
                          sub_eq_zero.mpr (hrows qd (Array.mem_of_getElem? hqd))
                        rw [hqj0, hqd0, mul_zero, add_zero] at hid
                        exact sub_eq_zero.mp hid
                      · exact hrows q (Array.mem_of_getElem? higet)

/-! ### Atomic step 7 (`applyDeadIsZero`) -/

/-- `applyDeadIsZero` is sound and complete via its logged `BackStep.deadIsZero`. -/
theorem applyDeadIsZero_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {r₁ r₂ inv o : ℕ} {out : Opt.Rows p × Opt.RowsOrigin} {step : Opt.Inline.BackStep p}
    (h : Opt.Inline.applyDeadIsZero rows r₁ r₂ inv o = some (out, step)) :
    RowsPassEquiv rows out step.apply := by
  unfold Opt.Inline.applyDeadIsZero at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
      decide_eq_false_iff_not, not_or, not_not] at hcond
    obtain ⟨⟨⟨⟨⟨hrNe, hinvIn⟩, hinvW⟩, hoIn⟩, hoW⟩, hioNe⟩ := hcond
    cases hq1 : rows.rows[r₁]? with
    | none => rw [hq1] at h; cases h
    | some q₁ =>
      cases hq2 : rows.rows[r₂]? with
      | none => rw [hq1, hq2] at h; cases h
      | some q₂ =>
        rw [hq1, hq2] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hzC2
          have hzC2' : Opt.isZeroForm (Opt.canonical q₂.C) = true := by simpa using hzC2
          cases hex2 : Opt.Inline.extractSingleWireFactor? o
              (Opt.canonical q₂.A) (Opt.canonical q₂.B) with
          | none => rw [hex2] at h; cases h
          | some pr2 =>
            rcases pr2 with ⟨k₃, E⟩
            cases hex1 : Opt.Inline.extractSingleWireFactor? inv
                (Opt.canonical q₁.A) (Opt.canonical q₁.B) with
            | none => rw [hex2, hex1] at h; cases h
            | some pr1 =>
              rcases pr1 with ⟨k₁, E₁⟩
              rw [hex2, hex1] at h
              dsimp only at h
              split at h
              · cases h
              · rename_i hEok
                have hEno : ∀ t ∈ E, t.1 ≠ inv ∧ t.1 ≠ o := by
                  intro t ht
                  have hfalse : (E.any (fun (u, _) ↦ u == inv || u == o)) = false := by
                    cases h1 : E.any (fun (u, _) ↦ u == inv || u == o)
                    · rfl
                    · exact False.elim (hEok (by simp [h1]))
                  have h1 := List.any_eq_false.mp hfalse t ht
                  simpa [Bool.or_eq_true, beq_iff_eq] using h1
                have hE1no : ∀ t ∈ E₁, t.1 ≠ inv ∧ t.1 ≠ o := by
                  intro t ht
                  have hfalse : (E₁.any (fun (u, _) ↦ u == inv || u == o)) = false := by
                    cases h1 : E₁.any (fun (u, _) ↦ u == inv || u == o)
                    · rfl
                    · exact False.elim (hEok (by simp [h1]))
                  have h1 := List.any_eq_false.mp hfalse t ht
                  simpa [Bool.or_eq_true, beq_iff_eq] using h1
                split at h
                · cases h
                · rename_i hmon
                  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                    beq_eq_false_iff_ne, not_or, not_ne_iff] at hmon
                  obtain ⟨⟨huE, huE1⟩, hkeyEq⟩ := hmon
                  cases hC1 : Opt.canonical q₁.C with
                  | nil => rw [hC1] at h; cases h
                  | cons t0 restC1 =>
                    cases restC1 with
                    | nil => rw [hC1] at h; cases h
                    | cons t1 restC2 =>
                      cases restC2 with
                      | cons _ _ => rw [hC1] at h; cases h
                      | nil =>
                        rcases t0 with ⟨w0, c0⟩
                        rcases t1 with ⟨wo, k₂⟩
                        rw [hC1] at h
                        dsimp only at h
                        split at h
                        · cases h
                        · rename_i hC1ok
                          simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
                            beq_eq_false_iff_ne, bne_eq_false_iff_eq, not_or, not_ne_iff] at hC1ok
                          obtain ⟨⟨⟨hw0, hwo⟩, hk2Val⟩, hc0k2Val⟩ := hC1ok
                          subst hw0
                          subst wo
                          set m := rows.rows.size
                          set okUnused := Opt.foldRange 0 m true fun ok i ↦
                            if !ok || i == r₁ || i == r₂ then ok
                            else match rows.rows[i]? with
                              | some qi => !Opt.Inline.rowMentions inv qi && !Opt.Inline.rowMentions o qi
                              | none => false
                          cases hokU : okUnused with
                          | false =>
                            change (if (!okUnused) = true then none else _) = some (out, step) at h
                            rw [hokU] at h
                            cases h
                          | true =>
                            change (if (!okUnused) = true then none else _) = some (out, step) at h
                            rw [hokU] at h
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨rfl, rfl⟩ := h
                            have hunused : ∀ i < m, i ≠ r₁ → i ≠ r₂ → ∀ qi, rows.rows[i]? = some qi →
                                Opt.Inline.rowMentions inv qi = false ∧
                                Opt.Inline.rowMentions o qi = false := by
                              have hf := foldRange_induction (n := m) (init := true)
                                (f := fun ok i ↦
                                  if !ok || i == r₁ || i == r₂ then ok
                                  else match rows.rows[i]? with
                                    | some qi => !Opt.Inline.rowMentions inv qi && !Opt.Inline.rowMentions o qi
                                    | none => false)
                                (P := fun k acc ↦ acc = true → ∀ i < k, i ≠ r₁ → i ≠ r₂ →
                                  ∀ qi, rows.rows[i]? = some qi →
                                    Opt.Inline.rowMentions inv qi = false ∧
                                    Opt.Inline.rowMentions o qi = false)
                                (fun _ i hi ↦ absurd hi (Nat.not_lt_zero i))
                                (fun k acc _ ih hnext i hi h1 h2 qi hqi ↦ by
                                  by_cases hacc : acc = true
                                  · subst hacc
                                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                                    · exact ih rfl i hlt h1 h2 qi hqi
                                    · have h1b : (i == r₁) = false := beq_false_of_ne h1
                                      have h2b : (i == r₂) = false := beq_false_of_ne h2
                                      rw [Bool.not_true, Bool.false_or, h1b, Bool.false_or, h2b,
                                        if_neg (by decide), hqi] at hnext
                                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnext
                                      exact hnext
                                  · have hf : acc = false := Bool.eq_false_iff.mpr hacc
                                    subst hf
                                    rw [Bool.not_false, Bool.true_or, Bool.true_or, if_pos rfl] at hnext
                                    cases hnext)
                              exact hf hokU
                            set kept := Opt.foldRange 0 m (Array.emptyWithCapacity (m - 2)) fun out i ↦
                              if i == r₁ || i == r₂ then out else out.push i
                            obtain ⟨hwfOut, hcompOut⟩ :=
                              select_filter_wf_complete hwf (m - 2) (fun i ↦ i == r₁ || i == r₂)
                            have hkept :=
                              foldRange_filter_spec m (m - 2) (fun i ↦ i == r₁ || i == r₂)
                            have huENe : (Opt.monic E).2 ≠ 0 := fun hz ↦ huE (by rw [hz, ZMod.val_zero])
                            have huE1Ne : (Opt.monic E₁).2 ≠ 0 := fun hz ↦ huE1 (by rw [hz, ZMod.val_zero])
                            have hc0Eq : c0 = -k₂ := eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).mp hc0k2Val)
                            obtain ⟨hk1Ne, hfac1⟩ := extractSingleWireFactor?_spec hex1
                            obtain ⟨_, hfac2⟩ := extractSingleWireFactor?_spec hex2
                            have hEmEq : (Opt.monic E₁).1 = (Opt.monic E).1 := by
                              rw [← unkey_key (Opt.monic E₁).1, ← unkey_key (Opt.monic E).1, hkeyEq]
                            refine ⟨⟨hwfOut, ?_, fun w i hi ↦ ?_⟩, hcompOut.complete⟩
                            · intro w ⟨h0, hsat⟩
                              set k₁Eff := k₁ * (Opt.monic E).2 * Opt.inv (Opt.monic E₁).2
                              have h0inv : 0 ≠ inv := by omega
                              have h0o : 0 ≠ o := by omega
                              have hw'0 : (Opt.Inline.BackStep.deadIsZero inv o E k₁Eff k₂).apply w 0 = 1 := by
                                dsimp only [Opt.Inline.BackStep.apply]
                                split <;> simp [Function.update_of_ne h0inv, Function.update_of_ne h0o, h0]
                              have hEw' : termsValue ((Opt.Inline.BackStep.deadIsZero inv o E k₁Eff k₂).apply w) E =
                                  evalCoeffs w E := by
                                rw [evalCoeffs_eq_termsValue]
                                refine termsValue_congr fun t ht ↦ ?_
                                have htNe := hEno t ht
                                dsimp only [Opt.Inline.BackStep.apply]
                                split <;> simp [Function.update_of_ne htNe.1, Function.update_of_ne htNe.2]
                              have hE1w' : termsValue ((Opt.Inline.BackStep.deadIsZero inv o E k₁Eff k₂).apply w) E₁ =
                                  termsValue w E₁ := by
                                refine termsValue_congr fun t ht ↦ ?_
                                have htNe := hE1no t ht
                                dsimp only [Opt.Inline.BackStep.apply]
                                split <;> simp [Function.update_of_ne htNe.1, Function.update_of_ne htNe.2]
                              have hE1Scale : termsValue w E₁ =
                                  (Opt.monic E).2 * Opt.inv (Opt.monic E₁).2 * evalCoeffs w E := by
                                have hrel : (Opt.monic E₁).2 * termsValue w E₁ =
                                    (Opt.monic E).2 * evalCoeffs w E := by
                                  rw [evalCoeffs_eq_termsValue, ← termsValue_monic, hEmEq, termsValue_monic]
                                have hinvE1 : Opt.inv (Opt.monic E₁).2 * (Opt.monic E₁).2 = 1 :=
                                  inv_mul_self_of_ne_zero huE1Ne
                                linear_combination Opt.inv (Opt.monic E₁).2 * hrel -
                                  termsValue w E₁ * hinvE1
                              refine ⟨hw'0, fun q hq ↦ ?_⟩
                              obtain ⟨i, higet⟩ := Array.mem_iff_getElem?.mp hq
                              have him : i < m := (Array.getElem?_eq_some_iff.mp higet).1
                              by_cases hi1 : i = r₁
                              · subst hi1
                                rw [hq1, Option.some.injEq] at higet
                                subst higet
                                have hC1eval : evalCoeffs
                                    ((Opt.Inline.BackStep.deadIsZero inv o E k₁Eff k₂).apply w) q₁.C =
                                    -k₂ + k₂ * (Opt.Inline.BackStep.deadIsZero inv o E k₁Eff k₂).apply w o := by
                                  rw [evalCoeffs_eq_termsValue, ← termsValue_canonical, hC1]
                                  simp [termsValue, hw'0, hc0Eq]
                                rw [NormalQuadratic.Holds, hC1eval, evalCoeffs_eq_termsValue,
                                  evalCoeffs_eq_termsValue, ← termsValue_canonical (a := q₁.A),
                                  ← termsValue_canonical (a := q₁.B), hfac1, hE1w', hE1Scale]
                                dsimp only [Opt.Inline.BackStep.apply]
                                split
                                · rename_i hze
                                  have he0 : evalCoeffs w E = 0 := (ZMod.val_eq_zero _).mp (beq_iff_eq.mp hze)
                                  simp [Function.update_self, Function.update_of_ne (Ne.symm hioNe), he0]
                                · rename_i hze
                                  have heNe : evalCoeffs w E ≠ 0 := fun hz ↦
                                    hze (beq_iff_eq.mpr (by rw [hz, ZMod.val_zero]))
                                  have hkEffNe : k₁Eff ≠ 0 :=
                                    mul_ne_zero (mul_ne_zero hk1Ne huENe) (inv_ne_zero_of_ne_zero huE1Ne)
                                  have hkeNe : k₁Eff * evalCoeffs w E ≠ 0 := mul_ne_zero hkEffNe heNe
                                  have hinvKe : Opt.inv (k₁Eff * evalCoeffs w E) *
                                      (k₁Eff * evalCoeffs w E) = 1 :=
                                    inv_mul_self_of_ne_zero hkeNe
                                  simp only [Function.update_self,
                                    Function.update_of_ne (Ne.symm hioNe), mul_zero, add_zero]
                                  linear_combination (-k₂) * hinvKe
                              · by_cases hi2 : i = r₂
                                · subst hi2
                                  rw [hq2, Option.some.injEq] at higet
                                  subst higet
                                  have hC20 : evalCoeffs
                                      ((Opt.Inline.BackStep.deadIsZero inv o E k₁Eff k₂).apply w) q₂.C = 0 := by
                                    rw [evalCoeffs_eq_termsValue, ← termsValue_canonical]
                                    exact termsValue_of_isZeroForm _ hzC2'
                                  rw [NormalQuadratic.Holds, hC20, evalCoeffs_eq_termsValue,
                                    evalCoeffs_eq_termsValue, ← termsValue_canonical (a := q₂.A),
                                    ← termsValue_canonical (a := q₂.B), hfac2, hEw']
                                  dsimp only [Opt.Inline.BackStep.apply]
                                  split
                                  · rename_i hze
                                    have he0 : evalCoeffs w E = 0 :=
                                      (ZMod.val_eq_zero _).mp (beq_iff_eq.mp hze)
                                    rw [he0, mul_zero]
                                  · simp [Function.update_of_ne (Ne.symm hioNe)]
                                · have hdropFalse : (i == r₁ || i == r₂) = false := by
                                    simp [beq_false_of_ne hi1, beq_false_of_ne hi2]
                                  have hmem : q ∈ (Opt.Rows.select rows kept).1.rows := by
                                    rw [Opt.Rows.mem_select]
                                    exact ⟨i, (hkept.2 i).mpr ⟨him, hdropFalse⟩, higet⟩
                                  have hqiH : q.Holds w := hsat q hmem
                                  obtain ⟨hminv, hmo⟩ := hunused i him hi1 hi2 q higet
                                  dsimp only [Opt.Inline.BackStep.apply]
                                  split
                                  · exact (holds_update_of_rowMentions_false hminv _ _).mpr
                                      ((holds_update_of_rowMentions_false hmo _ _).mpr hqiH)
                                  · exact (holds_update_of_rowMentions_false hminv _ _).mpr
                                      ((holds_update_of_rowMentions_false hmo _ _).mpr hqiH)
                            · dsimp only [Opt.Inline.BackStep.apply]
                              have hiInv : i ≠ inv := by omega
                              have hiO : i ≠ o := by omega
                              split <;> simp [Function.update_of_ne hiInv, Function.update_of_ne hiO]

/-! ### Composing steps along `runWithLog` -/

/-! ### Interval narrowing and redundant gate elimination soundness and completeness -/

/-- Passing a negated guard returning `none` gives the true guard and the continuation equation. -/
private theorem ite_not_none_eq_some {α : Type} {c : Bool} {t : Option α} {y : α}
    (h : (if (!c) = true then none else t) = some y) : c = true ∧ t = some y := by
  cases c <;> simp_all

/-- Extracting a `some` result from a boolean `if` yields both the true guard and value equality. -/
private theorem ite_some_eq_some {α : Type} {c : Bool} {x y : α}
    (h : (if c = true then some x else none) = some y) : c = true ∧ x = y := by
  cases c <;> simp_all

/-- Double negation of a boolean condition equals `true`. -/
private theorem not_not_eq_true {c : Bool} (h : ¬(!c) = true) : c = true := by
  cases c <;> simp_all

/-- `applyBitFormZero` is unconditionally sound and complete with `id`. -/
theorem applyBitFormZero_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {D : Coefficients p} {cert : Opt.Inline.IntervalCert p}
    {decomp? : Option (Opt.Inline.BinDecomp p × ℕ)} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyBitFormZero rows j D cert decomp? = some out) :
    RowsPassEquiv rows out id := by
  unfold Opt.Inline.applyBitFormZero at h
  split at h
  · cases h
  · rename_i hpre
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.not_eq_false', not_or, not_lt] at hpre
    have hnumW : 0 < rows.numWires := by omega
    have hDCan : CanonicalOver rows.numWires D :=
      isCanonicalOver_iff.mp (Bool.eq_true_of_not_eq_false hpre.2)
    cases hqj : rows.rows[j]? with
    | none => rw [hqj] at h; cases h
    | some qj =>
      rw [hqj] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hnotBit
        have hbit : Opt.Inline.isBitFormRow qj D = true :=
          Bool.eq_true_of_not_eq_false (by simpa using hnotBit)
        set emptyExcl := Array.replicate rows.rows.size false
        set bounds := Opt.Inline.evalIntervalCert rows.rows emptyExcl cert
        obtain ⟨hok, rfl⟩ := ite_some_eq_some h
        have hq'Can : CanonicalOver rows.numWires D ∧
            CanonicalOver rows.numWires ([(0, (1 : ZMod p))] : Coefficients p) ∧
            CanonicalOver rows.numWires ([] : Coefficients p) :=
          ⟨hDCan, canonicalOver_one hnumW, ⟨List.Pairwise.nil, fun _ hm ↦ absurd hm List.not_mem_nil⟩⟩
        refine setIfInBounds_soundComplete hwf hqj hq'Can fun w h0 hother ↦ ?_
        have hq'Holds : (⟨D, [(0, 1)], []⟩ : NormalQuadratic p).Holds w ↔ evalCoeffs w D = 0 := by
          simp [NormalQuadratic.Holds, evalCoeffs_eq_termsValue, termsValue, h0]
        rw [hq'Holds]
        constructor
        · intro hD0
          exact isBitFormRow_holds_of_bool h0 hbit (Or.inl hD0)
        · intro hqjH
          have hallRows : ∀ r q, r < rows.rows.size →
              emptyExcl[r]?.getD false = false →
              rows.rows[r]? = some q → q.Holds w := by
            intro r q hrlt _ hrget
            by_cases hrj : r = j
            · subst hrj
              rw [hqj, Option.some.injEq] at hrget
              subst hrget
              exact hqjH
            · exact hother r q hrlt hrj hrget
          have hb : BoundsSound w bounds := evalIntervalCert_sound h0 hallRows cert
          rcases Bool.or_eq_true_iff.mp hok with hdir | hdec
          · cases hget : bounds[Opt.key D]? with
            | none => rw [hget] at hdir; cases hdir
            | some pr =>
              obtain ⟨lo, hi⟩ := pr
              rw [hget] at hdir
              cases lo with
              | succ _ => cases hdir
              | zero =>
                cases hi with
                | succ _ => cases hdir
                | zero =>
                  have hI := boundsSound_lookup hb hget
                  have hv0 : (evalCoeffs w D).val = 0 := by
                    have := hI.2.2.2
                    omega
                  exact (ZMod.val_eq_zero _).mp hv0
          · cases hdp : decomp? with
            | none => rw [hdp] at hdec; cases hdec
            | some pr =>
              obtain ⟨decomp, w'⟩ := pr
              rw [hdp] at hdec
              simp only [Bool.and_eq_true] at hdec
              obtain ⟨⟨hchk, hexprB⟩, hhigh⟩ := hdec
              cases hget : bounds[Opt.key (Opt.canonical decomp.expr)]? with
              | none => rw [hget] at hexprB; cases hexprB
              | some prE =>
                obtain ⟨loE, hiE⟩ := prE
                rw [hget] at hexprB
                have hhiLt : hiE < 2 ^ w' := decide_eq_true_eq.mp hexprB
                have hIE := boundsSound_lookup hb hget
                have hvalLt : (evalCoeffs w (Opt.canonical decomp.expr)).val < 2 ^ w' :=
                  lt_of_le_of_lt hIE.2.2.2 hhiLt
                exact binDecomp_high_zero h0 hallRows hb hchk hvalLt hhigh

/-- `applyNonzeroFactorZero` is unconditionally sound and complete with `id`. -/
theorem applyNonzeroFactorZero_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {j : ℕ} {cert : Opt.Inline.IntervalCert p} {out : Opt.Rows p × Opt.RowsOrigin}
    (h : Opt.Inline.applyNonzeroFactorZero rows j cert = some out) :
    RowsPassEquiv rows out id := by
  unfold Opt.Inline.applyNonzeroFactorZero at h
  split at h
  · cases h
  · rename_i hnumW0
    have hnumW : 0 < rows.numWires := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hnumW0
      exact hnumW0
    cases hqj : rows.rows[j]? with
    | none => rw [hqj] at h; cases h
    | some qj =>
      rw [hqj] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hnotC
        have hCzero : Opt.isZeroForm (Opt.canonical qj.C) = true :=
          Bool.eq_true_of_not_eq_false (by simpa using hnotC)
        have hCeval : ∀ w : ℕ → ZMod p, evalCoeffs w qj.C = 0 := fun w ↦ by
          rw [evalCoeffs_eq_termsValue, ← termsValue_canonical, termsValue_of_isZeroForm w hCzero]
        split at h
        · rename_i hcA
          obtain rfl := Option.some.inj h
          simp only [Bool.and_eq_true] at hcA
          have hcanA : CanonicalOver rows.numWires (Opt.canonical qj.A) :=
            isCanonicalOver_iff.mp hcA.1.2
          have hq'Can : CanonicalOver rows.numWires (Opt.canonical qj.A) ∧
              CanonicalOver rows.numWires ([(0, (1 : ZMod p))] : Coefficients p) ∧
              CanonicalOver rows.numWires ([] : Coefficients p) :=
            ⟨hcanA, canonicalOver_one hnumW, ⟨List.Pairwise.nil, fun _ hm ↦ absurd hm List.not_mem_nil⟩⟩
          refine setIfInBounds_soundComplete hwf hqj hq'Can fun w h0 hother ↦ ?_
          have hq'H : (⟨Opt.canonical qj.A, [(0, 1)], []⟩ : NormalQuadratic p).Holds w ↔
              evalCoeffs w qj.A = 0 := by
            rw [NormalQuadratic.Holds, evalCoeffs_canonical]
            simp [evalCoeffs_eq_termsValue, termsValue, h0]
          rw [hq'H]
          constructor
          · intro hA0
            rw [NormalQuadratic.Holds, hA0, zero_mul, hCeval w]
          · intro hqjH
            have hallRows : ∀ r q, r < rows.rows.size →
                (Array.replicate rows.rows.size false)[r]?.getD false = false →
                rows.rows[r]? = some q → q.Holds w := by
              intro r q hrlt _ hrget
              by_cases hrj : r = j
              · subst hrj
                rw [hqj, Option.some.injEq] at hrget
                subst hrget
                exact hqjH
              · exact hother r q hrlt hrj hrget
            have hb := evalIntervalCert_sound h0 hallRows cert
            have hBne : evalCoeffs w qj.B ≠ 0 := by
              have hne := hasNonzeroBound_ne_zero hb hcA.2
              rwa [evalCoeffs_canonical] at hne
            have hmul0 : evalCoeffs w qj.A * evalCoeffs w qj.B = 0 := by
              rw [hqjH, hCeval w]
            exact (mul_eq_zero.mp hmul0).resolve_right hBne
        · split at h
          · rename_i hcB
            obtain rfl := Option.some.inj h
            simp only [Bool.and_eq_true] at hcB
            have hcanB : CanonicalOver rows.numWires (Opt.canonical qj.B) :=
              isCanonicalOver_iff.mp hcB.1.2
            have hq'Can : CanonicalOver rows.numWires (Opt.canonical qj.B) ∧
                CanonicalOver rows.numWires ([(0, (1 : ZMod p))] : Coefficients p) ∧
                CanonicalOver rows.numWires ([] : Coefficients p) :=
              ⟨hcanB, canonicalOver_one hnumW, ⟨List.Pairwise.nil, fun _ hm ↦ absurd hm List.not_mem_nil⟩⟩
            refine setIfInBounds_soundComplete hwf hqj hq'Can fun w h0 hother ↦ ?_
            have hq'H : (⟨Opt.canonical qj.B, [(0, 1)], []⟩ : NormalQuadratic p).Holds w ↔
                evalCoeffs w qj.B = 0 := by
              rw [NormalQuadratic.Holds, evalCoeffs_canonical]
              simp [evalCoeffs_eq_termsValue, termsValue, h0]
            rw [hq'H]
            constructor
            · intro hB0
              rw [NormalQuadratic.Holds, hB0, mul_zero, hCeval w]
            · intro hqjH
              have hallRows : ∀ r q, r < rows.rows.size →
                  (Array.replicate rows.rows.size false)[r]?.getD false = false →
                  rows.rows[r]? = some q → q.Holds w := by
                intro r q hrlt _ hrget
                by_cases hrj : r = j
                · subst hrj
                  rw [hqj, Option.some.injEq] at hrget
                  subst hrget
                  exact hqjH
                · exact hother r q hrlt hrj hrget
              have hb := evalIntervalCert_sound h0 hallRows cert
              have hAne : evalCoeffs w qj.A ≠ 0 := by
                have hne := hasNonzeroBound_ne_zero hb hcB.2
                rwa [evalCoeffs_canonical] at hne
              have hmul0 : evalCoeffs w qj.A * evalCoeffs w qj.B = 0 := by
                rw [hqjH, hCeval w]
              exact (mul_eq_zero.mp hmul0).resolve_left hAne
          · cases h

/-- `applyDeadNonzeroInv` is unconditionally sound and complete with its `.nonzeroInv` step. -/
theorem applyDeadNonzeroInv_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {d inv : ℕ} {cert : Opt.Inline.IntervalCert p}
    {out : Opt.Rows p × Opt.RowsOrigin} {step : Opt.Inline.BackStep p}
    (h : Opt.Inline.applyDeadNonzeroInv rows d inv cert = some (out, step)) :
    RowsPassEquiv rows out step.apply := by
  unfold Opt.Inline.applyDeadNonzeroInv at h
  split at h
  · cases h
  · rename_i hinv
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      not_or] at hinv
    cases hqd : rows.rows[d]? with
    | none => rw [hqd] at h; cases h
    | some qd =>
      rw [hqd] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hCnoInv
        have hCne : ∀ t ∈ Opt.canonical qd.C, t.1 ≠ inv := by
          intro t ht heq
          apply hCnoInv
          exact List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr heq⟩
        cases hfac : Opt.Inline.extractSingleWireFactor? inv (Opt.canonical qd.A)
            (Opt.canonical qd.B) with
        | none => rw [hfac] at h; cases h
        | some pr =>
          obtain ⟨k₁, E⟩ := pr
          rw [hfac] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i hEnoInv
            have hEne : ∀ t ∈ E, t.1 ≠ inv := by
              intro t ht heq
              apply hEnoInv
              exact List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr heq⟩
            split at h
            · cases h
            · rename_i hnotUnused
              have hokUnused := not_not_eq_true hnotUnused
              have hunused : ∀ i qi, i < rows.rows.size → i ≠ d → rows.rows[i]? = some qi →
                  Opt.Inline.rowMentions inv qi = false := by
                have hfold := foldRange_induction (n := rows.rows.size) (init := true)
                  (f := fun ok i ↦ if !ok || i == d then ok else match rows.rows[i]? with
                    | some qi => !Opt.Inline.rowMentions inv qi
                    | none => false)
                  (P := fun k ok ↦ ok = true → ∀ i qi, i < k → i ≠ d → rows.rows[i]? = some qi →
                    Opt.Inline.rowMentions inv qi = false)
                  (fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _))
                  (fun k ok _ ih hstep i qi hik hid hqi ↦ by
                    by_cases hok0 : ok = true
                    · by_cases hkd : k = d
                      · have hik' : i < k := by omega
                        exact ih hok0 i qi hik' hid hqi
                      · have hcond : (!ok || (k == d)) = false := by
                          simp [hok0, beq_false_of_ne hkd]
                        rw [hcond] at hstep
                        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt' | rfl
                        · exact ih hok0 i qi hlt' hid hqi
                        · rw [hqi] at hstep
                          simpa using hstep
                    · have hokF : ok = false := Bool.eq_false_iff.mpr hok0
                      rw [hokF] at hstep
                      simp at hstep)
                exact hfold hokUnused
              split at h
              · cases h
              · rename_i hnotNz
                have hnz : Opt.Inline.hasNonzeroBound
                    (Opt.Inline.evalIntervalCert rows.rows
                      ((Array.replicate rows.rows.size false).setIfInBounds d true) cert) E = true :=
                  Bool.eq_true_of_not_eq_false (by simpa using hnotNz)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                obtain ⟨hwfOut, hcomp⟩ := select_filter_wf_complete hwf (rows.rows.size - 1) (· == d)
                have hkept := foldRange_filter_spec rows.rows.size (rows.rows.size - 1) (· == d)
                refine ⟨⟨hwfOut, ?_, ?_⟩, hcomp.complete⟩
                · intro w ⟨h0, hsat⟩
                  have hother : ∀ r q, r < rows.rows.size →
                      ((Array.replicate rows.rows.size false).setIfInBounds d true)[r]?.getD false = false →
                      rows.rows[r]? = some q → q.Holds w := by
                    intro r q hrlt hex hget
                    have hrd : r ≠ d := by
                      intro heq; subst heq
                      rw [Array.getElem?_setIfInBounds, if_pos rfl, if_pos (by simp [hrlt])] at hex
                      simp at hex
                    have hmem : r ∈ Opt.foldRange 0 rows.rows.size
                        (Array.emptyWithCapacity (rows.rows.size - 1))
                        (fun out i ↦ if i == d then out else out.push i) :=
                      (hkept.2 r).mpr ⟨hrlt, beq_false_of_ne hrd⟩
                    exact hsat q ((Opt.Rows.mem_select ..).mpr ⟨r, hmem, hget⟩)
                  have hb := evalIntervalCert_sound h0 hother cert
                  have hEne0 : evalCoeffs w E ≠ 0 := hasNonzeroBound_ne_zero hb hnz
                  obtain ⟨hk1, hfacSpec⟩ := extractSingleWireFactor?_spec hfac
                  have hprodNe0 : k₁ * evalCoeffs w E ≠ 0 := mul_ne_zero hk1 hEne0
                  set w' := (Opt.Inline.BackStep.nonzeroInv inv E (Opt.canonical qd.C) k₁).apply w
                  have hinvNe0 : inv ≠ 0 := by omega
                  have hw'0 : w' 0 = 1 := by
                    simp [w', Opt.Inline.BackStep.apply, Function.update_of_ne hinvNe0.symm, h0]
                  refine ⟨hw'0, fun q hq ↦ ?_⟩
                  obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
                  have hrlt : r < rows.rows.size := (Array.getElem?_eq_some_iff.mp hrget).1
                  by_cases hrd : r = d
                  · subst hrd
                    rw [hqd, Option.some.injEq] at hrget
                    subst hrget
                    rw [NormalQuadratic.Holds, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
                      evalCoeffs_eq_termsValue, ← termsValue_canonical w' qd.A,
                      ← termsValue_canonical w' qd.B, hfacSpec w']
                    have hEeq : termsValue w' E = evalCoeffs w E := by
                      rw [evalCoeffs_eq_termsValue]
                      exact termsValue_update_of_not_mem w _ hEne
                    have hCeq : termsValue w' qd.C = evalCoeffs w (Opt.canonical qd.C) := by
                      rw [← termsValue_canonical, evalCoeffs_eq_termsValue]
                      exact termsValue_update_of_not_mem w _ hCne
                    rw [hEeq, hCeq]
                    have hw'inv : w' inv =
                        evalCoeffs w (Opt.canonical qd.C) * Opt.inv (k₁ * evalCoeffs w E) := by
                      simp [w', Opt.Inline.BackStep.apply, Function.update_self]
                    rw [hw'inv]
                    calc (k₁ * (evalCoeffs w (Opt.canonical qd.C) *
                            Opt.inv (k₁ * evalCoeffs w E))) * evalCoeffs w E
                        = evalCoeffs w (Opt.canonical qd.C) *
                            (Opt.inv (k₁ * evalCoeffs w E) * (k₁ * evalCoeffs w E)) := by ring
                      _ = evalCoeffs w (Opt.canonical qd.C) * 1 := by
                          rw [inv_mul_self_of_ne_zero hprodNe0]
                      _ = evalCoeffs w (Opt.canonical qd.C) := mul_one _
                  · have hmem : r ∈ Opt.foldRange 0 rows.rows.size
                        (Array.emptyWithCapacity (rows.rows.size - 1))
                        (fun out i ↦ if i == d then out else out.push i) :=
                      (hkept.2 r).mpr ⟨hrlt, beq_false_of_ne hrd⟩
                    have hqH : q.Holds w := hsat q ((Opt.Rows.mem_select ..).mpr ⟨r, hmem, hrget⟩)
                    exact (holds_update_of_rowMentions_false (hunused r q hrlt hrd hrget) w _).mpr hqH
                · intro w i hi
                  have hne : i ≠ inv := by omega
                  simp [Opt.Inline.BackStep.apply, Function.update_of_ne hne]

/-- `buildExcludedMask` returns a size-`m` boolean mask marking exactly the elements of `droppedRows`. -/
private theorem buildExcludedMask_spec {m : ℕ} {droppedRows : Array ℕ} {excluded : Array Bool}
    (h : Opt.Inline.buildExcludedMask m droppedRows = some excluded) :
    excluded.size = m ∧
    ∀ r, r < m → (excluded[r]?.getD false = true ↔ r ∈ droppedRows) := by
  unfold Opt.Inline.buildExcludedMask at h
  have hinv := Opt.foldIdx_induction (as := droppedRows)
    (init := (true, Array.replicate m false))
    (f := fun (ok, ex) r _ ↦
      if !ok then (false, ex)
      else if r < m && !(ex[r]?.getD true) then (true, ex.setIfInBounds r true)
      else (false, ex))
    (fun k p ↦ p.2.size = m ∧
      (p.1 = true → ∀ r, r < m → (p.2[r]?.getD false = true ↔ ∃ idx < k, droppedRows[idx]? = some r)))
    ⟨by simp, fun _ r hr ↦ by simp [hr]⟩
    (fun k hk p ⟨hsz, hiff⟩ ↦ by
      obtain ⟨ok, ex⟩ := p
      dsimp only at hsz hiff ⊢
      by_cases hok : ok = true
      · subst hok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : (decide (droppedRows[k] < m) && !(ex[droppedRows[k]]?.getD true)) = true
        · rw [if_pos hc]
          refine ⟨by rw [Array.size_setIfInBounds]; exact hsz, fun _ r hr ↦ ?_⟩
          rw [Array.getElem?_setIfInBounds]
          by_cases hreq : droppedRows[k] = r
          · rw [if_pos hreq, if_pos (by omega)]
            simp only [Option.getD_some, true_iff]
            exact ⟨k, Nat.lt_succ_self k, by rw [Array.getElem?_eq_getElem hk, hreq]⟩
          · rw [if_neg hreq]
            rw [hiff rfl r hr]
            constructor
            · rintro ⟨idx, hidx, hget⟩
              exact ⟨idx, Nat.lt_succ_of_lt hidx, hget⟩
            · rintro ⟨idx, hidx, hget⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hkeq
              · exact ⟨idx, hlt, hget⟩
              · subst idx
                rw [Array.getElem?_eq_getElem hk, Option.some.injEq] at hget
                exact absurd hget hreq
        · rw [if_neg hc]
          exact ⟨hsz, fun hf ↦ by cases hf⟩
      · have hokF : ok = false := Bool.eq_false_iff.mpr hok
        subst hokF
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hsz, fun hf ↦ by cases hf⟩)
  dsimp only at h hinv
  obtain ⟨hok, rfl⟩ := ite_some_eq_some h
  refine ⟨hinv.1, fun r hr ↦ ?_⟩
  rw [hinv.2 hok r hr]
  constructor
  · rintro ⟨idx, _, hget⟩
    exact Array.mem_of_getElem? hget
  · intro hmem
    obtain ⟨idx, hget⟩ := Array.mem_iff_getElem?.mp hmem
    exact ⟨idx, (Array.getElem?_eq_some_iff.mp hget).1, hget⟩

/-- `applyBitSlots` preserves holding of any row mentioning none of the slot wires. -/
private theorem holds_applyBitSlots_of_not_mentions [Fact p.Prime] (v : ℕ) {q : NormalQuadratic p} :
    ∀ (slots : List (ℕ × ℕ)) {w : ℕ → ZMod p},
      (∀ pr ∈ slots, Opt.Inline.rowMentions pr.1 q = false) →
      q.Holds w → q.Holds (Opt.Inline.applyBitSlots v w slots)
  | [], _, _, hq => hq
  | (wire, t) :: rest, w, hno, hq => by
    unfold Opt.Inline.applyBitSlots
    have hrest := holds_applyBitSlots_of_not_mentions v rest
      (fun pr hpr ↦ hno pr (List.mem_cons_of_mem _ hpr)) hq
    exact (holds_update_of_rowMentions_false (hno (wire, t) List.mem_cons_self) _ _).mpr hrest

/-- `applyDeadNum2bits` is unconditionally sound and complete with its `.deadNum2bits` step. -/
theorem applyDeadNum2bits_soundComplete [Fact p.Prime] {rows : Opt.Rows p} (hwf : rows.WF)
    {droppedRows : Array ℕ} {bitSlots : Array (ℕ × ℕ)} {decomp : Opt.Inline.BinDecomp p}
    {elimIdx? : Option ℕ} {cert : Opt.Inline.IntervalCert p}
    {out : Opt.Rows p × Opt.RowsOrigin} {step : Opt.Inline.BackStep p}
    (h : Opt.Inline.applyDeadNum2bits rows droppedRows bitSlots decomp elimIdx? cert =
      some (out, step)) :
    RowsPassEquiv rows out step.apply := by
  unfold Opt.Inline.applyDeadNum2bits at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hwp
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, not_or, not_not] at hwp
    have hpowP : 2 ^ decomp.width ≤ p := hwp.1
    have hdsz : decomp.digits.size = decomp.width := hwp.2
    split at h
    · cases h
    · rename_i hnotSlots
      have hslotsOk : Opt.Inline.checkBitSlots rows.numInputs rows.numWires decomp.width
          (Opt.canonical decomp.expr) [] bitSlots.toList = true :=
        Bool.eq_true_of_not_eq_false (by simpa using hnotSlots)
      obtain ⟨hnd, _, hslotProps⟩ := checkBitSlots_spec [] bitSlots.toList hslotsOk
      cases hex : Opt.Inline.buildExcludedMask rows.rows.size droppedRows with
      | none => rw [hex] at h; cases h
      | some excluded =>
        rw [hex] at h
        dsimp only at h
        obtain ⟨hexSz, hexIff⟩ := buildExcludedMask_spec hex
        split at h
        · cases h
        · rename_i hnotKept
          have hokKept := not_not_eq_true hnotKept
          have hkeptUnused : ∀ i qi, i < rows.rows.size → excluded[i]?.getD false = false →
              rows.rows[i]? = some qi →
              ∀ pr ∈ bitSlots.toList, Opt.Inline.rowMentions pr.1 qi = false := by
            have hfold := foldRange_induction (n := rows.rows.size) (init := true)
              (f := fun ok i ↦ if !ok || excluded[i]?.getD false then ok else match rows.rows[i]? with
                | some qi => !(bitSlots.toList.any fun (w, _) ↦ Opt.Inline.rowMentions w qi)
                | none => false)
              (P := fun k ok ↦ ok = true → ∀ i qi, i < k → excluded[i]?.getD false = false →
                rows.rows[i]? = some qi →
                ∀ pr ∈ bitSlots.toList, Opt.Inline.rowMentions pr.1 qi = false)
              (fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _))
              (fun k ok _ ih hstep i qi hik hexI hqi pr hpr ↦ by
                by_cases hok0 : ok = true
                · by_cases hexK : excluded[k]?.getD false = true
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt' | rfl
                    · exact ih hok0 i qi hlt' hexI hqi pr hpr
                    · rw [hexK] at hexI; cases hexI
                  · have hexKF : excluded[k]?.getD false = false := Bool.eq_false_iff.mpr hexK
                    have hcond : (!ok || excluded[k]?.getD false) = false := by simp [hok0, hexKF]
                    rw [hcond] at hstep
                    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt' | rfl
                    · exact ih hok0 i qi hlt' hexI hqi pr hpr
                    · rw [hqi] at hstep
                      simp only [Bool.not_eq_true', List.any_eq_false] at hstep
                      exact Bool.eq_false_iff.mpr (hstep pr hpr)
                · have hokF : ok = false := Bool.eq_false_iff.mpr hok0
                  rw [hokF] at hstep
                  simp at hstep)
            exact hfold hokKept
          obtain ⟨hshapeOk, h⟩ := ite_not_none_eq_some h
          have hshapeBranch :
              (∀ w : ℕ → ZMod p,
                let v := (evalCoeffs w (Opt.canonical decomp.expr)).val
                v < 2 ^ decomp.width →
                let w' := (Opt.Inline.BackStep.deadNum2bits bitSlots (Opt.canonical decomp.expr)).apply w
                w' 0 = 1 →
                (∀ pr ∈ bitSlots.toList, w' pr.1 = (((v / 2 ^ pr.2 % 2 : ℕ)) : ZMod p)) →
                evalCoeffs w' (Opt.canonical decomp.expr) = (v : ZMod p) →
                (∀ q, (bitSlots.toList.any fun (wi, _) ↦
                    Opt.Inline.isBitFormRow q [(wi, (1 : ZMod p))]) = true → q.Holds w') →
                ∀ r q, r ∈ droppedRows → rows.rows[r]? = some q → q.Holds w') := by
            intro w v hvLt w' hw'0 hw'Slot hexprEq hw'BitRow r q hrMem hrget
            have hdigitsLen : decomp.digits.toList.length = decomp.width := by simp [hdsz]
            cases elimIdx? with
            | none =>
              dsimp only at hshapeOk
              simp only [Bool.and_eq_true] at hshapeOk
              obtain ⟨hf1, hdropFold⟩ := hshapeOk
              have hdropPred := Opt.foldIdx_induction (as := droppedRows) (init := true)
                (f := fun ok r' _ ↦
                  if !ok then false
                  else match rows.rows[r']? with
                    | none => false
                    | some qr =>
                      (bitSlots.toList.any fun (wi, _) ↦
                        Opt.Inline.isBitFormRow qr [(wi, (1 : ZMod p))]) ||
                      match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
                      | some Lr =>
                        Opt.Inline.coeffsProportional (Opt.canonical Lr)
                          (Opt.canonical (Opt.Inline.decompSum decomp ++
                            Opt.negated (Opt.canonical decomp.expr)))
                      | none => false)
                (fun k ok ↦ ok = true → ∀ idx < k, ∀ r' qr,
                  droppedRows[idx]? = some r' → rows.rows[r']? = some qr →
                  (bitSlots.toList.any fun (wi, _) ↦
                    Opt.Inline.isBitFormRow qr [(wi, (1 : ZMod p))]) = true ∨
                  ∃ Lr, Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C = some Lr ∧
                    Opt.Inline.coeffsProportional (Opt.canonical Lr)
                      (Opt.canonical (Opt.Inline.decompSum decomp ++
                        Opt.negated (Opt.canonical decomp.expr))) = true)
                (fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _))
                (fun k hk ok ih hstep idx hidx r' qr hdget hqget ↦ by
                  by_cases hok0 : ok = true
                  · simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt' | hkeq
                    · exact ih hok0 idx hlt' r' qr hdget hqget
                    · subst idx
                      rw [Array.getElem?_eq_getElem hk, Option.some.injEq] at hdget
                      subst hdget
                      rw [hqget] at hstep
                      rcases Bool.or_eq_true_iff.mp hstep with hb1 | hlin1
                      · exact Or.inl hb1
                      · cases hl : Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
                        | none => rw [hl] at hlin1; cases hlin1
                        | some Lr => rw [hl] at hlin1; exact Or.inr ⟨Lr, rfl, hlin1⟩
                  · have hokF : ok = false := Bool.eq_false_iff.mpr hok0
                    simp [hokF] at hstep)
              obtain ⟨idx, hdget⟩ := Array.mem_iff_getElem?.mp hrMem
              rcases hdropPred hdropFold idx (Array.getElem?_eq_some_iff.mp hdget).1 r q hdget hrget with
                hbit | ⟨Lr, hlin, hprop⟩
              · exact hw'BitRow q hbit
              · have hsumEq : evalCoeffs w' (Opt.Inline.decompSum decomp) =
                    evalCoeffs w' (Opt.canonical decomp.expr) := by
                  rw [Opt.Inline.decompSum, evalCoeffs_canonical,
                    checkForm1Slots_eval 0 bitSlots.toList decomp.digits.toList hf1 hw'Slot,
                    hdigitsLen, sumBitsNat_zero_eq hvLt, hexprEq]
                have hbase0 : evalCoeffs w' (Opt.canonical (Opt.Inline.decompSum decomp ++
                    Opt.negated (Opt.canonical decomp.expr))) = 0 := by
                  rw [evalCoeffs_canonical, evalCoeffs_append, evalCoeffs_negated, hsumEq,
                    add_neg_cancel]
                have hLr0 := evalCoeffs_eq_zero_of_coeffsProportional hprop hbase0
                rw [evalCoeffs_canonical, evalCoeffs_eq_termsValue,
                  termsValue_linearForm? hw'0 hlin, termsValue_canonical,
                  termsValue_canonical] at hLr0
                rw [NormalQuadratic.Holds, evalCoeffs_eq_termsValue,
                  evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue]
                exact sub_eq_zero.mp hLr0
            | some k =>
              dsimp only at hshapeOk
              cases hf2 : Opt.Inline.checkForm2Slots 0 k bitSlots.toList decomp.digits.toList with
              | none => rw [hf2] at hshapeOk; cases hshapeOk
              | some Dk =>
                rw [hf2] at hshapeOk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hshapeOk
                obtain ⟨⟨hklt, hExprSum⟩, hdropFold⟩ := hshapeOk
                have hdropPred := Opt.foldIdx_induction (as := droppedRows) (init := true)
                  (f := fun ok r' _ ↦
                    if !ok then false
                    else match rows.rows[r']? with
                      | none => false
                      | some qr =>
                        (bitSlots.toList.any fun (wi, _) ↦
                          Opt.Inline.isBitFormRow qr [(wi, (1 : ZMod p))]) ||
                        Opt.Inline.isBitFormRow qr Dk)
                  (fun k' ok ↦ ok = true → ∀ idx < k', ∀ r' qr,
                    droppedRows[idx]? = some r' → rows.rows[r']? = some qr →
                    (bitSlots.toList.any fun (wi, _) ↦
                      Opt.Inline.isBitFormRow qr [(wi, (1 : ZMod p))]) = true ∨
                    Opt.Inline.isBitFormRow qr Dk = true)
                  (fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _))
                  (fun k' hk' ok ih hstep idx hidx r' qr hdget hqget ↦ by
                    by_cases hok0 : ok = true
                    · simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt' | hkeq
                      · exact ih hok0 idx hlt' r' qr hdget hqget
                      · subst idx
                        rw [Array.getElem?_eq_getElem hk', Option.some.injEq] at hdget
                        subst hdget
                        rw [hqget] at hstep
                        exact Bool.or_eq_true_iff.mp hstep
                    · have hokF : ok = false := Bool.eq_false_iff.mpr hok0
                      simp [hokF] at hstep)
                obtain ⟨idx, hdget⟩ := Array.mem_iff_getElem?.mp hrMem
                rcases hdropPred hdropFold idx (Array.getElem?_eq_some_iff.mp hdget).1 r q hdget hrget with
                  hbit | hDkBit
                · exact hw'BitRow q hbit
                · have hf2Ev := checkForm2Slots_eval 0 k bitSlots.toList decomp.digits.toList Dk hf2 hw'Slot
                  rw [hdigitsLen, sumBitsNat_zero_eq hvLt] at hf2Ev
                  have hsumEq : evalCoeffs w' (Opt.Inline.sumDigitsAux 0 decomp.digits.toList) =
                      (v : ZMod p) := by
                    have heqES := eq_of_coeffsEq hExprSum
                    rw [← evalCoeffs_canonical w' (Opt.Inline.sumDigitsAux 0 decomp.digits.toList),
                      ← Opt.Inline.decompSum, ← heqES, hexprEq]
                  rw [hsumEq] at hf2Ev
                  have hmulEq : (2 : ZMod p) ^ k * evalCoeffs w' Dk =
                      (2 : ZMod p) ^ k * (((v / 2 ^ k % 2 : ℕ)) : ZMod p) := by
                    linear_combination -hf2Ev
                  have h2kNe := two_pow_ne_zero_of_le_prime hklt hpowP
                  have hDkEq : evalCoeffs w' Dk = (((v / 2 ^ k % 2 : ℕ)) : ZMod p) :=
                    mul_left_cancel₀ h2kNe hmulEq
                  have hmod : v / 2 ^ k % 2 = 0 ∨ v / 2 ^ k % 2 = 1 := by omega
                  have hbool : evalCoeffs w' Dk = 0 ∨ evalCoeffs w' Dk = 1 := by
                    rw [hDkEq]
                    rcases hmod with h0m | h1m
                    · exact Or.inl (by simp [h0m])
                    · exact Or.inr (by simp [h1m])
                  exact isBitFormRow_holds_of_bool hw'0 hDkBit hbool
          cases hgetE : (Opt.Inline.evalIntervalCert rows.rows excluded cert)[
              Opt.key (Opt.canonical decomp.expr)]? with
          | none => rw [hgetE] at h; cases h
          | some prE =>
            obtain ⟨loE, hiE⟩ := prE
            rw [hgetE] at h
            dsimp only at h
            split at h
            · rename_i hhiLt
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
              obtain ⟨hwfOut, hcomp⟩ := select_filter_wf_complete hwf rows.rows.size
                (fun i ↦ excluded[i]?.getD false)
              have hkept := foldRange_filter_spec rows.rows.size rows.rows.size
                (fun i ↦ excluded[i]?.getD false)
              refine ⟨⟨hwfOut, ?_, ?_⟩, hcomp.complete⟩
              · intro w ⟨h0, hsat⟩
                have hother : ∀ r q, r < rows.rows.size → excluded[r]?.getD false = false →
                    rows.rows[r]? = some q → q.Holds w := by
                  intro r q hrlt hexF hrget
                  have hmem := (hkept.2 r).mpr ⟨hrlt, hexF⟩
                  exact hsat q ((Opt.Rows.mem_select ..).mpr ⟨r, hmem, hrget⟩)
                have hb := evalIntervalCert_sound h0 hother cert
                have hIE := boundsSound_lookup hb hgetE
                set v := (evalCoeffs w (Opt.canonical decomp.expr)).val
                have hvLt : v < 2 ^ decomp.width := lt_of_le_of_lt hIE.2.2.2 hhiLt
                set w' := (Opt.Inline.BackStep.deadNum2bits bitSlots (Opt.canonical decomp.expr)).apply w
                have hw'NotMem : ∀ i, (∀ pr ∈ bitSlots.toList, pr.1 ≠ i) → w' i = w i :=
                  fun i hne ↦ applyBitSlots_of_not_mem v w bitSlots.toList hne
                have hw'0 : w' 0 = 1 := by
                  rw [hw'NotMem 0 fun pr hpr ↦ by have := (hslotProps pr hpr).1; omega, h0]
                have hw'Slot : ∀ pr ∈ bitSlots.toList,
                    w' pr.1 = (((v / 2 ^ pr.2 % 2 : ℕ)) : ZMod p) :=
                  fun pr hpr ↦ applyBitSlots_of_mem v w hnd hpr
                have hw'BitRow : ∀ q,
                    (bitSlots.toList.any fun (wi, _) ↦
                      Opt.Inline.isBitFormRow q [(wi, (1 : ZMod p))]) = true →
                    q.Holds w' := by
                  intro q hbm
                  obtain ⟨pr, hpr, hbit⟩ := List.any_eq_true.mp hbm
                  have hev : evalCoeffs w' ([(pr.1, (1 : ZMod p))] : Coefficients p) =
                      (((v / 2 ^ pr.2 % 2 : ℕ)) : ZMod p) := by
                    simp [evalCoeffs_eq_termsValue, termsValue, hw'Slot pr hpr]
                  have hmod : v / 2 ^ pr.2 % 2 = 0 ∨ v / 2 ^ pr.2 % 2 = 1 := by omega
                  have hbool : evalCoeffs w' ([(pr.1, (1 : ZMod p))] : Coefficients p) = 0 ∨
                      evalCoeffs w' ([(pr.1, (1 : ZMod p))] : Coefficients p) = 1 := by
                    rw [hev]
                    rcases hmod with h0m | h1m
                    · exact Or.inl (by simp [h0m])
                    · exact Or.inr (by simp [h1m])
                  exact isBitFormRow_holds_of_bool hw'0 hbit hbool
                have hexprEq : evalCoeffs w' (Opt.canonical decomp.expr) = (v : ZMod p) := by
                  have hcg : evalCoeffs w' (Opt.canonical decomp.expr) =
                      evalCoeffs w (Opt.canonical decomp.expr) :=
                    evalCoeffs_congr fun term hterm ↦
                      hw'NotMem term.1 fun pr hpr ↦ ((hslotProps pr hpr).2.2.2 term hterm).symm
                  rw [hcg, ZMod.natCast_zmod_val]
                refine ⟨hw'0, fun q hq ↦ ?_⟩
                obtain ⟨r, hrget⟩ := Array.mem_iff_getElem?.mp hq
                have hrlt : r < rows.rows.size := (Array.getElem?_eq_some_iff.mp hrget).1
                by_cases hexR : excluded[r]?.getD false = true
                · exact hshapeBranch w hvLt hw'0 hw'Slot hexprEq hw'BitRow r q
                    ((hexIff r hrlt).mp hexR) hrget
                · have hexF : excluded[r]?.getD false = false := Bool.eq_false_iff.mpr hexR
                  have hqH := hother r q hrlt hexF hrget
                  exact holds_applyBitSlots_of_not_mentions v bitSlots.toList
                    (hkeptUnused r q hrlt hexF hrget) hqH
              · intro w i hi
                exact applyBitSlots_of_not_mem _ w bitSlots.toList fun pr hpr ↦ by
                  have := (hslotProps pr hpr).1
                  omega
            · cases h

/-- Prepending `(y, val)` to `ov` updates wire `y` in `lookupOverride`. -/
private theorem lookupOverride_cons (y : ℕ) (val : ZMod p) (ov : List (ℕ × ZMod p))
    (w : ℕ → ZMod p) :
    Opt.Inline.lookupOverride ((y, val) :: ov) w =
      Function.update (Opt.Inline.lookupOverride ov w) y val := by
  funext i
  unfold Opt.Inline.lookupOverride
  simp only [List.find?_cons]
  by_cases h : (y == i) = true
  · rw [h]
    have hyi : i = y := (beq_iff_eq.mp h).symm
    subst hyi
    simp [Function.update_self]
  · have hf : (y == i) = false := Bool.eq_false_iff.mpr h
    rw [hf]
    have hne : i ≠ y := fun e ↦ h (beq_iff_eq.mpr e.symm)
    rw [Function.update_of_ne hne]

/-- `prependBitSlotOverrides` matches `applyBitSlots` under `lookupOverride`. -/
private theorem lookupOverride_prependBitSlotOverrides [Fact p.Prime] (v : ℕ)
    (w : ℕ → ZMod p) (ov : List (ℕ × ZMod p)) :
    ∀ slots : List (ℕ × ℕ),
      Opt.Inline.lookupOverride (Opt.Inline.prependBitSlotOverrides v slots ov) w =
        Opt.Inline.applyBitSlots v (Opt.Inline.lookupOverride ov w) slots
  | [] => rfl
  | (wire, t) :: rest => by
    unfold Opt.Inline.prependBitSlotOverrides Opt.Inline.applyBitSlots
    rw [lookupOverride_cons, lookupOverride_prependBitSlotOverrides v w ov rest]

/-- `stepOverrides` matches `BackStep.apply` under `lookupOverride`. -/
private theorem lookupOverride_stepOverrides [Fact p.Prime] (step : Opt.Inline.BackStep p)
    (w : ℕ → ZMod p) (ov : List (ℕ × ZMod p)) :
    Opt.Inline.lookupOverride (step.stepOverrides w ov) w =
      step.apply (Opt.Inline.lookupOverride ov w) := by
  cases step with
  | wirePoly y P =>
    simp only [Opt.Inline.BackStep.stepOverrides, Opt.Inline.BackStep.apply, lookupOverride_cons]
  | freeRow v q =>
    simp only [Opt.Inline.BackStep.stepOverrides, Opt.Inline.BackStep.apply, lookupOverride_cons]
  | zeroWire v =>
    simp only [Opt.Inline.BackStep.stepOverrides, Opt.Inline.BackStep.apply, lookupOverride_cons]
  | deadIsZero inv o E k₁ k₂ =>
    unfold Opt.Inline.BackStep.stepOverrides Opt.Inline.BackStep.apply
    dsimp only
    split <;> simp only [lookupOverride_cons]
  | nonzeroInv inv E C k₁ =>
    simp only [Opt.Inline.BackStep.stepOverrides, Opt.Inline.BackStep.apply, lookupOverride_cons]
  | deadNum2bits bitSlots E =>
    unfold Opt.Inline.BackStep.stepOverrides Opt.Inline.BackStep.apply
    dsimp only
    exact lookupOverride_prependBitSlotOverrides _ w ov bitSlots.toList

/-- Empty inline log keeps the witness unchanged. -/
theorem applyBack_empty [Fact p.Prime] (w : ℕ → ZMod p) :
    Opt.Inline.applyBack #[] w = w := by
  funext i
  simp [Opt.Inline.applyBack, Opt.Inline.evalOverrides, Opt.foldRange_eq,
    Opt.Inline.lookupOverride]

/-- Appending `step` to the inline log applies `step.apply` first in `applyBack`. -/
theorem applyBack_push [Fact p.Prime] (log : Opt.Inline.InlineLog p) (step : Opt.Inline.BackStep p)
    (w : ℕ → ZMod p) :
    Opt.Inline.applyBack (log.push step) w =
      Opt.Inline.applyBack log (step.apply w) := by
  unfold Opt.Inline.applyBack Opt.Inline.evalOverrides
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
  have hrel : ∀ (l : List ℕ), (∀ k ∈ l, k < log.size) →
      ∀ (ov₁ ov₂ : List (ℕ × ZMod p)),
        Opt.Inline.lookupOverride ov₁ w = Opt.Inline.lookupOverride ov₂ (step.apply w) →
        Opt.Inline.lookupOverride
          (l.foldl (fun ov k ↦ match (log.push step)[log.size - (k + 1)]? with
            | some s => s.stepOverrides w ov
            | none => ov) ov₁) w =
        Opt.Inline.lookupOverride
          (l.foldl (fun ov k ↦ match log[log.size - 1 - k]? with
            | some s => s.stepOverrides (step.apply w) ov
            | none => ov) ov₂) (step.apply w) := by
    intro l
    induction l with
    | nil => intro _ _ _ heq; exact heq
    | cons k rest ih =>
      intro hlt ov₁ ov₂ heq
      have hk : k < log.size := hlt k List.mem_cons_self
      have hidx : log.size - (k + 1) = log.size - 1 - k := by omega
      have hlt' : log.size - 1 - k < log.size := by omega
      simp only [List.foldl_cons, hidx, Array.getElem?_push_lt hlt',
        ← Array.getElem?_eq_getElem hlt']
      refine ih (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)) _ _ ?_
      cases hget : log[log.size - 1 - k]? with
      | none => exact heq
      | some s =>
        rw [lookupOverride_stepOverrides, lookupOverride_stepOverrides, heq]
  have hinit : Opt.Inline.lookupOverride (step.stepOverrides w []) w =
      Opt.Inline.lookupOverride [] (step.apply w) := by
    rw [lookupOverride_stepOverrides]
    rfl
  exact hrel (List.range' 0 log.size) (fun k hk ↦ by simpa [List.mem_range'] using hk)
    (step.stepOverrides w []) [] hinit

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

/-- `stepZeroFactorRewrite` preserves `RowsPassEquiv`. -/
private theorem stepZeroFactorRewrite_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (j r : ℕ) :
    RowsPassEquiv rows (Opt.Inline.stepZeroFactorRewrite st j r).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepZeroFactorRewrite st j r).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepZeroFactorRewrite
  dsimp only
  cases hr : Opt.Inline.applyZeroFactorRewrite cur j r with
  | none => exact h
  | some out =>
    exact h.trans (applyZeroFactorRewrite_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepModLinearRewrite` preserves `RowsPassEquiv`. -/
private theorem stepModLinearRewrite_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (j r : ℕ) (M : Opt.Poly4 p) (q' : NormalQuadratic p) :
    RowsPassEquiv rows (Opt.Inline.stepModLinearRewrite st j r M q').1.1
      (Opt.Inline.applyBack (Opt.Inline.stepModLinearRewrite st j r M q').1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepModLinearRewrite
  dsimp only
  cases hr : Opt.Inline.applyModLinearRewrite cur j r M q' with
  | none => exact h
  | some out =>
    exact h.trans (applyModLinearRewrite_soundComplete h.wf hr) (fun _ _ ↦ trivial)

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
    have hback : Opt.Inline.applyBack (log.push (.wirePoly y P_y)) =
        fun w ↦ Opt.Inline.applyBack log (Function.update w y (Opt.Poly4.eval w P_y)) :=
      funext fun w ↦ applyBack_push log (.wirePoly y P_y) w
    rw [hback]
    exact h.trans (applyWireInline_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepDistributiveInline` preserves `RowsPassEquiv`. -/
private theorem stepDistributiveInline_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (y d j : ℕ) (q' : NormalQuadratic p) :
    RowsPassEquiv rows (Opt.Inline.stepDistributiveInline st y d j q').1.1
      (Opt.Inline.applyBack (Opt.Inline.stepDistributiveInline st y d j q').1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepDistributiveInline
  dsimp only
  cases hqd : cur.rows[d]? with
  | none => exact h
  | some qd =>
    cases hr : Opt.Inline.applyDistributiveInline cur y d j q' with
    | none => exact h
    | some out =>
      have hback : Opt.Inline.applyBack (log.push (.freeRow y qd)) =
          fun w ↦ Opt.Inline.applyBack log ((Opt.Inline.BackStep.freeRow y qd).apply w) :=
        funext (applyBack_push log (.freeRow y qd))
      rw [hback]
      exact h.trans (applyDistributiveInline_soundComplete h.wf hqd hr) (fun _ _ ↦ trivial)

/-- `stepDeadZeroFactor` preserves `RowsPassEquiv`. -/
private theorem stepDeadZeroFactor_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (d v : ℕ) :
    RowsPassEquiv rows (Opt.Inline.stepDeadZeroFactor st d v).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepDeadZeroFactor st d v).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepDeadZeroFactor
  dsimp only
  cases hr : Opt.Inline.applyDeadZeroFactor cur d v with
  | none => exact h
  | some out =>
    have hback : Opt.Inline.applyBack (log.push (.zeroWire v)) =
        fun w ↦ Opt.Inline.applyBack log ((Opt.Inline.BackStep.zeroWire v).apply w) :=
      funext (applyBack_push log (.zeroWire v))
    rw [hback]
    exact h.trans (applyDeadZeroFactor_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepDeadFreeRow` preserves `RowsPassEquiv`. -/
private theorem stepDeadFreeRow_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (d v : ℕ) :
    RowsPassEquiv rows (Opt.Inline.stepDeadFreeRow st d v).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepDeadFreeRow st d v).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepDeadFreeRow
  dsimp only
  cases hr : Opt.Inline.applyDeadFreeRow cur d v with
  | none => exact h
  | some res =>
    obtain ⟨out, qd⟩ := res
    have hback : Opt.Inline.applyBack (log.push (.freeRow v qd)) =
        fun w ↦ Opt.Inline.applyBack log ((Opt.Inline.BackStep.freeRow v qd).apply w) :=
      funext (applyBack_push log (.freeRow v qd))
    rw [hback]
    exact h.trans (applyDeadFreeRow_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepDeadIsZero` preserves `RowsPassEquiv`. -/
private theorem stepDeadIsZero_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (r₁ r₂ inv o : ℕ) :
    RowsPassEquiv rows (Opt.Inline.stepDeadIsZero st r₁ r₂ inv o).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepDeadIsZero st r₁ r₂ inv o).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepDeadIsZero
  dsimp only
  cases hr : Opt.Inline.applyDeadIsZero cur r₁ r₂ inv o with
  | none => exact h
  | some res =>
    obtain ⟨out, step⟩ := res
    have hback : Opt.Inline.applyBack (log.push step) =
        fun w ↦ Opt.Inline.applyBack log (step.apply w) :=
      funext (applyBack_push log step)
    rw [hback]
    exact h.trans (applyDeadIsZero_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepBitFormZero` preserves `RowsPassEquiv`. -/
private theorem stepBitFormZero_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (j : ℕ) (D : Coefficients p) (cert : Opt.Inline.IntervalCert p)
    (decomp? : Option (Opt.Inline.BinDecomp p × ℕ)) :
    RowsPassEquiv rows (Opt.Inline.stepBitFormZero st j D cert decomp?).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepBitFormZero st j D cert decomp?).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepBitFormZero
  dsimp only
  cases hr : Opt.Inline.applyBitFormZero cur j D cert decomp? with
  | none => exact h
  | some out => exact h.trans (applyBitFormZero_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepNonzeroFactorZero` preserves `RowsPassEquiv`. -/
private theorem stepNonzeroFactorZero_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (j : ℕ) (cert : Opt.Inline.IntervalCert p) :
    RowsPassEquiv rows (Opt.Inline.stepNonzeroFactorZero st j cert).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepNonzeroFactorZero st j cert).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepNonzeroFactorZero
  dsimp only
  cases hr : Opt.Inline.applyNonzeroFactorZero cur j cert with
  | none => exact h
  | some out => exact h.trans (applyNonzeroFactorZero_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepDeadNonzeroInv` preserves `RowsPassEquiv`. -/
private theorem stepDeadNonzeroInv_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (d inv : ℕ) (cert : Opt.Inline.IntervalCert p) :
    RowsPassEquiv rows (Opt.Inline.stepDeadNonzeroInv st d inv cert).1.1
      (Opt.Inline.applyBack (Opt.Inline.stepDeadNonzeroInv st d inv cert).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepDeadNonzeroInv
  dsimp only
  cases hr : Opt.Inline.applyDeadNonzeroInv cur d inv cert with
  | none => exact h
  | some res =>
    obtain ⟨out, step⟩ := res
    have hback : Opt.Inline.applyBack (log.push step) =
        fun w ↦ Opt.Inline.applyBack log (step.apply w) :=
      funext (applyBack_push log step)
    rw [hback]
    exact h.trans (applyDeadNonzeroInv_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `stepDeadNum2bits` preserves `RowsPassEquiv`. -/
private theorem stepDeadNum2bits_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (droppedRows : Array ℕ) (bitSlots : Array (ℕ × ℕ)) (decomp : Opt.Inline.BinDecomp p)
    (elimIdx? : Option ℕ) (cert : Opt.Inline.IntervalCert p) :
    RowsPassEquiv rows (Opt.Inline.stepDeadNum2bits st droppedRows bitSlots decomp elimIdx? cert).1.1
      (Opt.Inline.applyBack
        (Opt.Inline.stepDeadNum2bits st droppedRows bitSlots decomp elimIdx? cert).1.2) := by
  obtain ⟨⟨cur, orig⟩, log⟩ := st
  unfold Opt.Inline.stepDeadNum2bits
  dsimp only
  cases hr : Opt.Inline.applyDeadNum2bits cur droppedRows bitSlots decomp elimIdx? cert with
  | none => exact h
  | some res =>
    obtain ⟨out, step⟩ := res
    have hback : Opt.Inline.applyBack (log.push step) =
        fun w ↦ Opt.Inline.applyBack log (step.apply w) :=
      funext (applyBack_push log step)
    rw [hback]
    exact h.trans (applyDeadNum2bits_soundComplete h.wf hr) (fun _ _ ↦ trivial)

/-- `narrowDecompStep` preserves `RowsPassEquiv`. -/
private theorem narrowDecompStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (idx : Opt.Inline.IntervalIndex p) (acc : Opt.Inline.InlineState p × Bool)
    (disc : Opt.Inline.DiscoveredDecomp p) (k : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.narrowDecompStep idx acc disc k).1.1
      (Opt.Inline.applyBack (Opt.Inline.narrowDecompStep idx acc disc k).1.2) := by
  obtain ⟨st', changed⟩ := acc
  unfold Opt.Inline.narrowDecompStep
  dsimp only at hacc ⊢
  cases idx.evalLinearBound disc.decomp.expr with
  | none => exact hacc
  | some res =>
    obtain ⟨⟨_, hi⟩, exprCert⟩ := res
    dsimp only
    by_cases hcond : (!(decide ((if hi == 0 then 0 else Nat.log2 hi + 1) < disc.decomp.width) &&
        decide (hi < 2 ^ (if hi == 0 then 0 else Nat.log2 hi + 1)))) = true
    · rw [if_pos hcond]; exact hacc
    · rw [if_neg hcond]
      exact foldRange_inv
        (fun a : Opt.Inline.InlineState p × Opt.Inline.IntervalCert p × Bool ↦
          RowsPassEquiv rows a.1.1 (Opt.Inline.applyBack a.1.2)) hacc
        fun t a _ ha ↦ by
          obtain ⟨st1, cert1, ch1⟩ := a
          dsimp only at ha ⊢
          cases disc.digitRows[t]? with
          | none => exact ha
          | some j =>
            cases disc.decomp.digits[t]? with
            | none => exact ha
            | some dt =>
              exact stepBitFormZero_equiv ha j (Opt.canonical dt) cert1 _

/-- `zeroBitFormStep` preserves `RowsPassEquiv`. -/
private theorem zeroBitFormStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (idx : Opt.Inline.IntervalIndex p) (acc : Opt.Inline.InlineState p × Bool)
    (entry : ℕ × Coefficients p) (k : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.zeroBitFormStep idx acc entry k).1.1
      (Opt.Inline.applyBack (Opt.Inline.zeroBitFormStep idx acc entry k).1.2) := by
  obtain ⟨st', changed⟩ := acc
  obtain ⟨r, D⟩ := entry
  unfold Opt.Inline.zeroBitFormStep
  dsimp only at hacc ⊢
  have hsecond : ∀ (st1 : Opt.Inline.InlineState p),
      RowsPassEquiv rows st1.1 (Opt.Inline.applyBack st1.2) →
      RowsPassEquiv rows
        (if (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))).isEmpty then (st1, changed)
          else match idx.evalLinearBound (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) with
            | some ((0, 0), cert) =>
              let (st2, ok2) := Opt.Inline.stepBitFormZero st1 r
                (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) cert none
              (st2, changed || ok2)
            | _ => (st1, changed)).1.1
        (Opt.Inline.applyBack
          (if (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))).isEmpty then (st1, changed)
            else match idx.evalLinearBound (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) with
              | some ((0, 0), cert) =>
                let (st2, ok2) := Opt.Inline.stepBitFormZero st1 r
                  (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) cert none
                (st2, changed || ok2)
              | _ => (st1, changed)).1.2) := by
    intro st1 h1
    split
    · exact h1
    · cases idx.evalLinearBound (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) with
      | none => exact h1
      | some res =>
        obtain ⟨⟨lo, hi⟩, cert⟩ := res
        cases lo with
        | succ _ => exact h1
        | zero =>
          cases hi with
          | succ _ => exact h1
          | zero => exact stepBitFormZero_equiv h1 r _ cert none
  cases idx.evalLinearBound (Opt.canonical D) with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hsecond st' hacc
  | some res =>
    obtain ⟨⟨lo, hi⟩, cert⟩ := res
    cases lo with
    | succ _ =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hsecond st' hacc
    | zero =>
      cases hi with
      | succ _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hsecond st' hacc
      | zero =>
        simp only
        have hstep1 := stepBitFormZero_equiv hacc r (Opt.canonical D) cert none
        rcases h1r : Opt.Inline.stepBitFormZero st' r (Opt.canonical D) cert none with ⟨st1, ok1⟩
        rw [h1r] at hstep1
        dsimp only at hstep1 ⊢
        cases ok1 with
        | true => simp only [↓reduceIte]; exact hstep1
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hsecond st1 hstep1

/-- `nonzeroFactorStep` preserves `RowsPassEquiv`. -/
private theorem nonzeroFactorStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (idx : Opt.Inline.IntervalIndex p) (acc : Opt.Inline.InlineState p × Bool) (j : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.nonzeroFactorStep idx acc j).1.1
      (Opt.Inline.applyBack (Opt.Inline.nonzeroFactorStep idx acc j).1.2) := by
  obtain ⟨st', changed⟩ := acc
  unfold Opt.Inline.nonzeroFactorStep
  dsimp only at hacc ⊢
  cases st'.1.1.rows[j]? with
  | none => exact hacc
  | some qj =>
    dsimp only
    split
    · exact hacc
    · split
      · exact hacc
      · rename_i cert _
        exact stepNonzeroFactorZero_equiv hacc j cert

/-- `simplifyIntervalRows` preserves `RowsPassEquiv`. -/
private theorem simplifyIntervalRows_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2)) :
    RowsPassEquiv rows (Opt.Inline.simplifyIntervalRows st).1.1
      (Opt.Inline.applyBack (Opt.Inline.simplifyIntervalRows st).1.2) := by
  unfold Opt.Inline.simplifyIntervalRows
  dsimp only
  set idx := Opt.Inline.discoverIntervals st.1.1 (Array.replicate st.1.1.rows.size false)
  have h1 : RowsPassEquiv rows
      (Opt.foldIdx idx.decomps (st, false) (Opt.Inline.narrowDecompStep idx)).1.1
      (Opt.Inline.applyBack
        (Opt.foldIdx idx.decomps (st, false) (Opt.Inline.narrowDecompStep idx)).1.2) :=
    foldIdx_inv (fun acc : Opt.Inline.InlineState p × Bool ↦
      RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) h
      fun k _ acc hacc ↦ narrowDecompStep_equiv idx acc idx.decomps[k] k hacc
  have h2 : RowsPassEquiv rows
      (Opt.foldIdx idx.bitFormRows
        ((Opt.foldIdx idx.decomps (st, false) (Opt.Inline.narrowDecompStep idx)).1,
          (Opt.foldIdx idx.decomps (st, false) (Opt.Inline.narrowDecompStep idx)).2)
        (Opt.Inline.zeroBitFormStep idx)).1.1
      (Opt.Inline.applyBack
        (Opt.foldIdx idx.bitFormRows
          ((Opt.foldIdx idx.decomps (st, false) (Opt.Inline.narrowDecompStep idx)).1,
            (Opt.foldIdx idx.decomps (st, false) (Opt.Inline.narrowDecompStep idx)).2)
          (Opt.Inline.zeroBitFormStep idx)).1.2) :=
    foldIdx_inv (fun acc : Opt.Inline.InlineState p × Bool ↦
      RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) h1
      fun k _ acc hacc ↦ zeroBitFormStep_equiv idx acc idx.bitFormRows[k] k hacc
  exact foldRange_inv (fun acc : Opt.Inline.InlineState p × Bool ↦
    RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) h2
    fun j acc _ hacc ↦ nonzeroFactorStep_equiv idx acc j hacc

/-- `dropDeadNonzeroInvStep` preserves `RowsPassEquiv`. -/
private theorem dropDeadNonzeroInvStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (useRows : Array (Array ℕ)) (idx0 : Opt.Inline.IntervalIndex p)
    (acc : Opt.Inline.InlineState p × Bool) (idx : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.dropDeadNonzeroInvStep useRows idx0 acc idx).1.1
      (Opt.Inline.applyBack (Opt.Inline.dropDeadNonzeroInvStep useRows idx0 acc idx).1.2) := by
  obtain ⟨st', dropped⟩ := acc
  unfold Opt.Inline.dropDeadNonzeroInvStep
  dsimp only at hacc ⊢
  cases dropped with
  | true => simp only [↓reduceIte]; exact hacc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact hacc
    · split
      · exact hacc
      · cases (useRows[st'.1.1.numWires - 1 - idx]?.getD #[])[0]? with
        | none => exact hacc
        | some d =>
          dsimp only
          cases st'.1.1.rows[d]? with
          | none => exact hacc
          | some qd =>
            dsimp only
            split
            · exact hacc
            · cases Opt.Inline.extractSingleWireFactor? (st'.1.1.numWires - 1 - idx)
                  (Opt.canonical qd.A) (Opt.canonical qd.B) with
              | none => exact hacc
              | some pr =>
                obtain ⟨_, E⟩ := pr
                dsimp only
                split
                · exact hacc
                · split
                  · exact hacc
                  · rename_i cert _
                    exact stepDeadNonzeroInv_equiv hacc d (st'.1.1.numWires - 1 - idx) cert

/-- `dropDeadNum2bitsStep` preserves `RowsPassEquiv`. -/
private theorem dropDeadNum2bitsStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (useRows : Array (Array ℕ)) (idx0 : Opt.Inline.IntervalIndex p)
    (acc : Opt.Inline.InlineState p × Bool)
    (disc : Opt.Inline.DiscoveredDecomp p) (k : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.dropDeadNum2bitsStep useRows idx0 acc disc k).1.1
      (Opt.Inline.applyBack (Opt.Inline.dropDeadNum2bitsStep useRows idx0 acc disc k).1.2) := by
  obtain ⟨st', dropped⟩ := acc
  unfold Opt.Inline.dropDeadNum2bitsStep
  dsimp only at hacc ⊢
  cases dropped with
  | true => simp only [↓reduceIte]; exact hacc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases disc.bitSlots? with
    | none => exact hacc
    | some slots =>
      dsimp only
      by_cases hpre : (!(decide (2 ^ disc.decomp.width ≤ p) &&
          Opt.Inline.checkBitSlots st'.1.1.numInputs st'.1.1.numWires disc.decomp.width
            (Opt.canonical disc.decomp.expr) [] slots.toList)) = true
      · rw [if_pos hpre]; exact hacc
      · rw [if_neg hpre]
        cases Opt.Inline.buildExcludedMask st'.1.1.rows.size disc.droppedRows with
        | none => exact hacc
        | some excluded =>
          dsimp only
          by_cases hloc : (!(slots.toList.all fun (w, _) ↦
              Opt.foldIdx (useRows[w]?.getD #[]) true fun ok r _ ↦
                ok && excluded[r]?.getD false)) = true
          · rw [if_pos hloc]; exact hacc
          · rw [if_neg hloc]
            cases idx0.evalLinearBound (Opt.canonical disc.decomp.expr) with
            | none => simp only [Bool.not_false, ↓reduceIte]; exact hacc
            | some res0 =>
              obtain ⟨⟨_, hi0⟩, _⟩ := res0
              dsimp only
              split
              · exact hacc
              · cases (Opt.Inline.discoverIntervals st'.1.1 excluded).evalLinearBound
                    (Opt.canonical disc.decomp.expr) with
                | none => exact hacc
                | some res =>
                  obtain ⟨⟨_, hi⟩, cert⟩ := res
                  dsimp only
                  by_cases hhi : hi < 2 ^ disc.decomp.width
                  · rw [if_pos hhi]
                    exact stepDeadNum2bits_equiv hacc disc.droppedRows slots disc.decomp disc.elimIdx? cert
                  · rw [if_neg hhi]; exact hacc

/-- `dropDeadIntervalSweep` preserves `RowsPassEquiv`. -/
private theorem dropDeadIntervalSweep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2)) :
    RowsPassEquiv rows (Opt.Inline.dropDeadIntervalSweep st).1.1
      (Opt.Inline.applyBack (Opt.Inline.dropDeadIntervalSweep st).1.2) := by
  unfold Opt.Inline.dropDeadIntervalSweep
  dsimp only
  set idx0 := Opt.Inline.discoverIntervals st.1.1 (Array.replicate st.1.1.rows.size false)
  have hinv : ∀ (useRows : Array (Array ℕ)),
      RowsPassEquiv rows
        (Opt.foldRange 0 (st.1.1.numWires - (st.1.1.numInputs + 1)) (st, false)
          (Opt.Inline.dropDeadNonzeroInvStep useRows idx0)).1.1
        (Opt.Inline.applyBack
          (Opt.foldRange 0 (st.1.1.numWires - (st.1.1.numInputs + 1)) (st, false)
            (Opt.Inline.dropDeadNonzeroInvStep useRows idx0)).1.2) :=
    fun useRows ↦ foldRange_inv
      (fun acc : Opt.Inline.InlineState p × Bool ↦
        RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) h
      fun k acc _ hacc ↦ dropDeadNonzeroInvStep_equiv useRows idx0 acc k hacc
  split
  · exact hinv _
  · exact foldIdx_inv (fun acc : Opt.Inline.InlineState p × Bool ↦
      RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) (hinv _)
      fun k _ acc hacc ↦ dropDeadNum2bitsStep_equiv _ idx0 acc _ k hacc

/-- `tryModLinearWire` preserves `RowsPassEquiv`. -/
private theorem tryModLinearWire_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (twoTermMap : Std.HashMap ℕ (ℕ × Coefficients p × ZMod p)) (j : ℕ)
    (acc : Opt.Inline.InlineState p × Bool) (w : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.tryModLinearWire twoTermMap j acc w).1.1
      (Opt.Inline.applyBack (Opt.Inline.tryModLinearWire twoTermMap j acc w).1.2) := by
  obtain ⟨st', changed⟩ := acc
  unfold Opt.Inline.tryModLinearWire
  dsimp only at hacc ⊢
  cases st'.1.1.rows[j]? with
  | none => exact hacc
  | some qj =>
    cases twoTermMap[w]? with
    | none => exact hacc
    | some entry =>
      rcases entry with ⟨r, L_w, invCw⟩
      dsimp only
      split
      · exact hacc
      · split
        · exact hacc
        · split
          · exact hacc
          · split
            · exact stepModLinearRewrite_equiv hacc j r _ _
            · exact hacc

/-- `simplifyImpliedZeroRowStep` preserves `RowsPassEquiv`. -/
private theorem simplifyImpliedZeroRowStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (zeroMap : Std.HashMap (List (ℕ × ℕ)) ℕ)
    (twoTermMap : Std.HashMap ℕ (ℕ × Coefficients p × ZMod p))
    (acc : Opt.Inline.InlineState p × Bool) (j : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.simplifyImpliedZeroRowStep zeroMap twoTermMap acc j).1.1
      (Opt.Inline.applyBack (Opt.Inline.simplifyImpliedZeroRowStep zeroMap twoTermMap acc j).1.2) := by
  obtain ⟨st', changed⟩ := acc
  unfold Opt.Inline.simplifyImpliedZeroRowStep
  dsimp only at hacc ⊢
  cases st'.1.1.rows[j]? with
  | none => exact hacc
  | some qj =>
    dsimp only
    split
    · exact hacc
    · split
      · exact stepZeroFactorRewrite_equiv hacc j _
      · split
        · exact hacc
        · set ws := (((Opt.canonical qj.A).map (·.1) ++ (Opt.canonical qj.B).map (·.1)).filter
            fun w ↦ w > 0 && twoTermMap.contains w).eraseDups
          have hfold : ∀ (l : List ℕ) (a : Opt.Inline.InlineState p × Bool),
              RowsPassEquiv rows a.1.1 (Opt.Inline.applyBack a.1.2) →
              RowsPassEquiv rows
                (l.foldl (Opt.Inline.tryModLinearWire twoTermMap j) a).1.1
                (Opt.Inline.applyBack
                  (l.foldl (Opt.Inline.tryModLinearWire twoTermMap j) a).1.2) := by
            intro l
            induction l with
            | nil => intro a ha; exact ha
            | cons w rest ih =>
              intro a ha
              rw [List.foldl_cons]
              exact ih _ (tryModLinearWire_equiv twoTermMap j a w ha)
          have hmid := hfold ws (st', changed) hacc
          set mid := List.foldl (Opt.Inline.tryModLinearWire twoTermMap j) (st', changed) ws
          cases mid.1.1.1.rows[j]? with
          | none => exact hmid
          | some qj' =>
            dsimp only
            split
            · exact hmid
            · split
              · exact stepZeroFactorRewrite_equiv hmid j _
              · exact hmid

/-- `simplifyImpliedZeroRows` preserves `RowsPassEquiv`. -/
private theorem simplifyImpliedZeroRows_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2)) :
    RowsPassEquiv rows (Opt.Inline.simplifyImpliedZeroRows st).1.1
      (Opt.Inline.applyBack (Opt.Inline.simplifyImpliedZeroRows st).1.2) := by
  unfold Opt.Inline.simplifyImpliedZeroRows
  dsimp only
  split
  · exact h
  · exact foldRange_inv
      (fun acc : Opt.Inline.InlineState p × Bool ↦
        RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) h
      fun j acc _ hacc ↦ simplifyImpliedZeroRowStep_equiv _ _ acc j hacc

/-- `dropDeadWireStep` preserves `RowsPassEquiv`. -/
private theorem dropDeadWireStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (startRows : Opt.Rows p) (useRows : Array (Array ℕ))
    (acc : Opt.Inline.InlineState p × Array (Option ℕ) × Array Bool × Bool) (idx : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows (Opt.Inline.dropDeadWireStep startRows useRows acc idx).1.1
      (Opt.Inline.applyBack (Opt.Inline.dropDeadWireStep startRows useRows acc idx).1.2) := by
  obtain ⟨st', o2c, rt, ch⟩ := acc
  unfold Opt.Inline.dropDeadWireStep
  dsimp only at hacc ⊢
  set v := startRows.numWires - 1 - idx
  by_cases hv : v ≤ startRows.numInputs
  · rw [if_pos hv]; exact hacc
  · rw [if_neg hv]
    set rs := useRows[v]?.getD #[]
    by_cases hrs : (rs.size != 1) = true
    · rw [if_pos hrs]; exact hacc
    · rw [if_neg hrs]
      cases h0 : rs[0]? with
      | none => exact hacc
      | some d0 =>
        dsimp only
        by_cases hrt : rt[d0]?.getD true = true
        · rw [if_pos hrt]; exact hacc
        · rw [if_neg hrt]
          cases hcur : (o2c[d0]?).join with
          | none => exact hacc
          | some dCur =>
            dsimp only
            have hfree := stepDeadFreeRow_equiv hacc dCur v
            rcases hfr : Opt.Inline.stepDeadFreeRow st' dCur v with ⟨st1, okFree⟩
            rw [hfr] at hfree
            dsimp only at hfree ⊢
            cases okFree with
            | true => simp only [↓reduceIte]; exact hfree
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hzero := stepDeadZeroFactor_equiv hfree dCur v
              rcases hzr : Opt.Inline.stepDeadZeroFactor st1 dCur v with ⟨st2, okZero⟩
              rw [hzr] at hzero
              dsimp only at hzero ⊢
              cases okZero with
              | true => simp only [↓reduceIte]; exact hzero
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases startRows.rows[d0]? with
                | none => exact hzero
                | some q1 =>
                  dsimp only
                  cases Opt.canonical q1.C with
                  | nil => exact hzero
                  | cons t0 rest1 =>
                    cases rest1 with
                    | nil => exact hzero
                    | cons t1 rest2 =>
                      cases rest2 with
                      | cons _ _ => exact hzero
                      | nil =>
                        rcases t0 with ⟨w0, _⟩
                        rcases t1 with ⟨o, _⟩
                        dsimp only
                        by_cases ho : (w0 == 0 && startRows.numInputs < o && o < startRows.numWires && o != v) = true
                        · rw [if_pos ho]
                          split
                          · exact hzero
                          · rename_i r20 _
                            by_cases hrt2 : rt[r20]?.getD true = true
                            · rw [if_pos hrt2]; exact hzero
                            · rw [if_neg hrt2]
                              cases (o2c[r20]?).join with
                              | none => exact hzero
                              | some r2Cur =>
                                dsimp only
                                have hiz := stepDeadIsZero_equiv hzero dCur r2Cur v o
                                rcases hizr : Opt.Inline.stepDeadIsZero st2 dCur r2Cur v o with ⟨st3, okIz⟩
                                rw [hizr] at hiz
                                dsimp only at hiz ⊢
                                cases okIz <;>
                                  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                                    ↓reduceIte] <;>
                                  exact hiz
                        · rw [if_neg ho]; exact hzero

/-- `dropDeadUnits` preserves `RowsPassEquiv`. -/
private theorem dropDeadUnits_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2)) :
    RowsPassEquiv rows (Opt.Inline.dropDeadUnits st).1.1
      (Opt.Inline.applyBack (Opt.Inline.dropDeadUnits st).1.2) := by
  unfold Opt.Inline.dropDeadUnits
  have hgo : ∀ (fuel : ℕ) (st' : Opt.Inline.InlineState p) (any : Bool),
      RowsPassEquiv rows st'.1 (Opt.Inline.applyBack st'.2) →
      RowsPassEquiv rows (Opt.Inline.dropDeadUnits.go fuel st' any).1.1
        (Opt.Inline.applyBack (Opt.Inline.dropDeadUnits.go fuel st' any).1.2) := by
    intro fuel
    induction fuel with
    | zero => intro st' any hst; exact hst
    | succ fuel ih =>
      intro st' any hst
      unfold Opt.Inline.dropDeadUnits.go
      dsimp only
      have hsweep : ∀ (useRows : Array (Array ℕ)),
          RowsPassEquiv rows
            (Opt.foldRange 0 (st'.1.1.numWires - (st'.1.1.numInputs + 1))
              (st', Array.ofFn (fun i : Fin st'.1.1.rows.size ↦ some i.val),
                Array.replicate st'.1.1.rows.size false, false)
              (Opt.Inline.dropDeadWireStep st'.1.1 useRows)).1.1
            (Opt.Inline.applyBack
              (Opt.foldRange 0 (st'.1.1.numWires - (st'.1.1.numInputs + 1))
                (st', Array.ofFn (fun i : Fin st'.1.1.rows.size ↦ some i.val),
                  Array.replicate st'.1.1.rows.size false, false)
                (Opt.Inline.dropDeadWireStep st'.1.1 useRows)).1.2) :=
        fun useRows ↦ foldRange_inv
          (fun acc : Opt.Inline.InlineState p × Array (Option ℕ) × Array Bool × Bool ↦
            RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) hst
          fun idx acc _ hacc ↦ dropDeadWireStep_equiv _ useRows acc idx hacc
      split
      · exact ih _ true (hsweep _)
      · split
        · exact ih _ true (dropDeadIntervalSweep_equiv (hsweep _))
        · exact dropDeadIntervalSweep_equiv (hsweep _)
  exact hgo _ st false h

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

/-- `distributiveInlineStep` preserves `RowsPassEquiv`. -/
private theorem distributiveInlineStep_equiv [Fact p.Prime] {rows : Opt.Rows p}
    (numInputs : ℕ) (useRows : Array (Array ℕ)) (mulUses : Array ℕ)
    (acc : Opt.Inline.InlineState p × Array (Option ℕ) × Array Bool × Bool) (idx : ℕ)
    (hacc : RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2)) :
    RowsPassEquiv rows
      (Opt.Inline.distributiveInlineStep numInputs useRows mulUses acc idx).1.1
      (Opt.Inline.applyBack
        (Opt.Inline.distributiveInlineStep numInputs useRows mulUses acc idx).1.2) := by
  obtain ⟨st', o2c, rt, ch⟩ := acc
  unfold Opt.Inline.distributiveInlineStep
  dsimp only at hacc ⊢
  split
  · exact hacc
  · split
    · split
      · exact hacc
      · split
        · rename_i dCur jCur _ _
          split
          · exact hacc
          · split
            · split
              · exact hacc
              · rename_i q' _
                have hstep := stepDistributiveInline_equiv hacc (numInputs + 1 + idx) dCur jCur q'
                rcases hs : Opt.Inline.stepDistributiveInline st' (numInputs + 1 + idx) dCur jCur q' with
                  ⟨st1, ok⟩
                rw [hs] at hstep
                dsimp only at hstep ⊢
                cases ok <;> exact hstep
            · exact hacc
        · exact hacc
    · exact hacc

/-- `distributiveInlineRound` preserves `RowsPassEquiv`. -/
private theorem distributiveInlineRound_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2))
    (useRows : Array (Array ℕ)) (mulUses : Array ℕ) :
    RowsPassEquiv rows (Opt.Inline.distributiveInlineRound st useRows mulUses).1.1
      (Opt.Inline.applyBack (Opt.Inline.distributiveInlineRound st useRows mulUses).1.2) := by
  unfold Opt.Inline.distributiveInlineRound
  dsimp only
  exact foldRange_inv
    (fun acc : Opt.Inline.InlineState p × Array (Option ℕ) × Array Bool × Bool ↦
      RowsPassEquiv rows acc.1.1 (Opt.Inline.applyBack acc.1.2))
    h (fun i acc _ hacc ↦ distributiveInlineStep_equiv _ useRows mulUses acc i hacc)

/-- `runRound` preserves `RowsPassEquiv`. -/
private theorem runRound_equiv [Fact p.Prime] {rows : Opt.Rows p}
    {st : Opt.Inline.InlineState p} (h : RowsPassEquiv rows st.1 (Opt.Inline.applyBack st.2)) :
    RowsPassEquiv rows (Opt.Inline.runRound st).1.1
      (Opt.Inline.applyBack (Opt.Inline.runRound st).1.2) := by
  unfold Opt.Inline.runRound
  dsimp only
  exact dropDeadUnits_equiv (distributiveInlineRound_equiv (inlineWiresRound_equiv
    (simplifyIntervalRows_equiv (simplifyBoolRows_equiv (simplifyImpliedZeroRows_equiv h) _))
    _ _ _) _ _)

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
