import Clap.SoundComplete.Stages.RowsPass
import Clap.SoundComplete.Stages.Poly4
import Clap.Compiler.Opt.Interval

/-! Soundness of interval certificates and binary decompositions on lowered rows. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : ℕ}

/-- Non-wrapping integer interval membership `lo ≤ x.val ≤ hi < p`. -/
def InInterval (p : ℕ) [Fact p.Prime] (x : ZMod p) (lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ hi < p ∧ lo ≤ x.val ∧ x.val ≤ hi

/-- Every entry in `bounds` is a sound interval bound on `w`. -/
def BoundsSound [Fact p.Prime] (w : ℕ → ZMod p) (bounds : Opt.Inline.BoundsMap) : Prop :=
  ∀ k lo hi, bounds[k]? = some (lo, hi) → InInterval p (evalCoeffs w (unkey k)) lo hi

/-- A prime modulus is strictly greater than one. -/
private theorem prime_one_lt [Fact p.Prime] : 1 < p :=
  Nat.Prime.one_lt Fact.out

/-- `rowAllowed` returns only a non-excluded in-bounds row. -/
theorem rowAllowed_spec {rows : Array (NormalQuadratic p)} {excluded : Array Bool}
    {r : ℕ} {q : NormalQuadratic p}
    (h : Opt.Inline.rowAllowed rows excluded r = some q) :
    r < rows.size ∧ excluded[r]?.getD false = false ∧ rows[r]? = some q := by
  unfold Opt.Inline.rowAllowed at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    exact ⟨hc.1, hc.2, h⟩
  · cases h

/-- Equal integer keys imply equal linear forms. -/
theorem eq_of_coeffsEq [Fact p.Prime] {a b : Coefficients p}
    (h : Opt.Inline.coeffsEq a b = true) : a = b := by
  unfold Opt.Inline.coeffsEq at h
  rw [← unkey_key a, ← unkey_key b, beq_iff_eq.mp h]

/-- Evaluating a canonical form equals evaluating the original form. -/
theorem evalCoeffs_canonical [Fact p.Prime] (w : ℕ → ZMod p) (a : Coefficients p) :
    evalCoeffs w (Opt.canonical a) = evalCoeffs w a := by
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, termsValue_canonical]

/-- Evaluating a scaled form scales its value. -/
theorem evalCoeffs_scaled [Fact p.Prime] (w : ℕ → ZMod p) (k : ZMod p) (a : Coefficients p) :
    evalCoeffs w (Opt.scaled k a) = k * evalCoeffs w a := by
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, termsValue_scaled]

/-- Evaluating a negated form negates its value. -/
theorem evalCoeffs_negated [Fact p.Prime] (w : ℕ → ZMod p) (a : Coefficients p) :
    evalCoeffs w (Opt.negated a) = -evalCoeffs w a := by
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, termsValue_negated]

/-- Evaluating an appended form sums its values. -/
theorem evalCoeffs_append [Fact p.Prime] (w : ℕ → ZMod p) (a b : Coefficients p) :
    evalCoeffs w (a ++ b) = evalCoeffs w a + evalCoeffs w b := by
  rw [evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
    termsValue_append]

/-- A form proportional to a vanishing linear form vanishes. -/
theorem evalCoeffs_eq_zero_of_coeffsProportional [Fact p.Prime] {w : ℕ → ZMod p}
    {target base : Coefficients p}
    (hprop : Opt.Inline.coeffsProportional target base = true)
    (hbase : evalCoeffs w base = 0) :
    evalCoeffs w target = 0 := by
  unfold Opt.Inline.coeffsProportional at hprop
  cases target with
  | nil => rfl
  | cons t rest =>
    cases base with
    | nil => cases hprop
    | cons b brest =>
      dsimp only at hprop
      split at hprop
      · have heq := eq_of_coeffsEq hprop
        rw [heq, evalCoeffs_scaled, hbase, mul_zero]
      · cases hprop

/-- `nonzeroScaleOf?` extracts a nonzero scalar `k` with `target = Opt.scaled k base`. -/
theorem nonzeroScaleOf?_spec [Fact p.Prime] {target base : Coefficients p} {k : ZMod p}
    (h : Opt.Inline.nonzeroScaleOf? target base = some k) :
    k ≠ 0 ∧ target = Opt.scaled k base := by
  unfold Opt.Inline.nonzeroScaleOf? at h
  cases target with
  | nil => cases h
  | cons t ts =>
    cases base with
    | nil => cases h
    | cons b bs =>
      obtain ⟨w0, d0⟩ := t
      obtain ⟨w1, b1⟩ := b
      dsimp only at h
      split at h
      · split at h
        · rename_i hc
          obtain rfl := Option.some.inj h
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          exact ⟨fun hz ↦ hc.1 (by rw [hz, ZMod.val_zero]), eq_of_coeffsEq hc.2⟩
        · cases h
      · cases h

/-- `isFactoredBitFormRow q D` means `ofQuadratic q` evaluates to `k * (D - D^2)` for nonzero `k`. -/
theorem isFactoredBitFormRow_spec [Fact p.Prime] {q : NormalQuadratic p} {D : Coefficients p}
    (h : Opt.Inline.isFactoredBitFormRow q D = true) :
    ∃ k : ZMod p, k ≠ 0 ∧ ∀ w : ℕ → ZMod p, w 0 = 1 →
      Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) =
        k * (evalCoeffs w D - evalCoeffs w D * evalCoeffs w D) := by
  unfold Opt.Inline.isFactoredBitFormRow at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hnotC
    have hCzero : Opt.isZeroForm (Opt.canonical q.C) = true :=
      Bool.eq_true_of_not_eq_false (by simpa using hnotC)
    have hcompEv : ∀ w : ℕ → ZMod p, w 0 = 1 →
        evalCoeffs w (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) =
          1 - evalCoeffs w D := fun w h0 ↦ by
      rw [evalCoeffs_canonical, evalCoeffs_eq_termsValue, termsValue_cons, h0, mul_one,
        ← evalCoeffs_eq_termsValue, evalCoeffs_negated, evalCoeffs_canonical, sub_eq_add_neg]
    have hCev : ∀ w : ℕ → ZMod p, evalCoeffs w q.C = 0 := fun w ↦ by
      rw [evalCoeffs_eq_termsValue, ← termsValue_canonical, termsValue_of_isZeroForm w hCzero]
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · cases ha : Opt.Inline.nonzeroScaleOf? (Opt.canonical q.A) (Opt.canonical D) with
      | none => rw [ha] at h1; cases h1
      | some k1 =>
        cases hb : Opt.Inline.nonzeroScaleOf? (Opt.canonical q.B)
            (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) with
        | none => rw [ha, hb] at h1; cases h1
        | some k2 =>
          rw [ha, hb] at h1
          obtain ⟨hk1, hAeq⟩ := nonzeroScaleOf?_spec ha
          obtain ⟨hk2, hBeq⟩ := nonzeroScaleOf?_spec hb
          refine ⟨k1 * k2, mul_ne_zero hk1 hk2, fun w h0 ↦ ?_⟩
          rw [eval_poly4_ofQuadratic h0, hCev w, sub_zero,
            ← evalCoeffs_canonical w q.A, ← evalCoeffs_canonical w q.B,
            hAeq, hBeq, evalCoeffs_scaled, evalCoeffs_scaled, hcompEv w h0, evalCoeffs_canonical]
          ring
    · cases ha : Opt.Inline.nonzeroScaleOf? (Opt.canonical q.A)
          (Opt.canonical ((0, 1) :: Opt.negated (Opt.canonical D))) with
      | none => rw [ha] at h2; cases h2
      | some k1 =>
        cases hb : Opt.Inline.nonzeroScaleOf? (Opt.canonical q.B) (Opt.canonical D) with
        | none => rw [ha, hb] at h2; cases h2
        | some k2 =>
          rw [ha, hb] at h2
          obtain ⟨hk1, hAeq⟩ := nonzeroScaleOf?_spec ha
          obtain ⟨hk2, hBeq⟩ := nonzeroScaleOf?_spec hb
          refine ⟨k1 * k2, mul_ne_zero hk1 hk2, fun w h0 ↦ ?_⟩
          rw [eval_poly4_ofQuadratic h0, hCev w, sub_zero,
            ← evalCoeffs_canonical w q.A, ← evalCoeffs_canonical w q.B,
            hAeq, hBeq, evalCoeffs_scaled, evalCoeffs_scaled, hcompEv w h0, evalCoeffs_canonical]
          ring

/-- `isBitFormRow q D` means `ofQuadratic q` evaluates to `k * (D - D^2)` for nonzero `k`. -/
theorem isBitFormRow_spec [Fact p.Prime] {q : NormalQuadratic p} {D : Coefficients p}
    (h : Opt.Inline.isBitFormRow q D = true) :
    ∃ k : ZMod p, k ≠ 0 ∧ ∀ w : ℕ → ZMod p, w 0 = 1 →
      Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) =
        k * (evalCoeffs w D - evalCoeffs w D * evalCoeffs w D) := by
  unfold Opt.Inline.isBitFormRow at h
  split at h
  · rename_i hfac
    exact isFactoredBitFormRow_spec hfac
  · split at h
    · cases h
    · dsimp only at h
      set fD := Opt.Poly4.ofCoeffs D
      set g := Opt.Poly4.sub fD (Opt.Poly4.mulRaw fD fD)
      cases hg : g with
      | nil => rw [hg] at h; cases h
      | cons head tail =>
        obtain ⟨m0, g0⟩ := head
        rw [hg] at h
        dsimp only at h
        split at h
        · cases h
        · simp only [Bool.and_eq_true, bne_iff_ne] at h
          set fq := Opt.Poly4.ofQuadratic q
          set k := Opt.Poly4.coeffOf m0 fq * Opt.inv g0
          refine ⟨k, fun hk0 ↦ h.1 (by rw [hk0, ZMod.val_zero]), fun w h0 ↦ ?_⟩
          have hsub : (Opt.Poly4.sub fq (Opt.Poly4.scale k g)).isEmpty = true := by
            rw [hg]; exact h.2
          have heq := eval_eq_of_sub_isEmpty hsub w
          rw [heq, eval_poly4_scale]
          simp only [g, fD, eval_poly4_sub, eval_poly4_mulRaw, eval_poly4_ofCoeffs h0]

/-- A holding bit-form row forces `evalCoeffs w D` to be zero or one. -/
theorem isBitFormRow_bool [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    {q : NormalQuadratic p} {D : Coefficients p}
    (hbit : Opt.Inline.isBitFormRow q D = true) (hq : q.Holds w) :
    evalCoeffs w D = 0 ∨ evalCoeffs w D = 1 := by
  obtain ⟨k, hk, hspec⟩ := isBitFormRow_spec hbit
  have hfq : Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q) = 0 := by
    rw [eval_poly4_ofQuadratic h0, sub_eq_zero]
    exact hq
  rw [hspec w h0] at hfq
  have hd : evalCoeffs w D - evalCoeffs w D * evalCoeffs w D = 0 :=
    (mul_eq_zero.mp hfq).resolve_left hk
  have hfac : evalCoeffs w D * (1 - evalCoeffs w D) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp hfac with hz | h1
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp h1).symm

/-- A bit-form row holds whenever `evalCoeffs w D` is zero or one. -/
theorem isBitFormRow_holds_of_bool [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1)
    {q : NormalQuadratic p} {D : Coefficients p}
    (hbit : Opt.Inline.isBitFormRow q D = true)
    (hb : evalCoeffs w D = 0 ∨ evalCoeffs w D = 1) :
    q.Holds w := by
  obtain ⟨k, _, hspec⟩ := isBitFormRow_spec hbit
  rw [NormalQuadratic.Holds, ← sub_eq_zero, ← eval_poly4_ofQuadratic h0, hspec w h0]
  rcases hb with h | h <;> simp [h]

/-- Any value equal to zero or one lies in `[0, 1]`. -/
theorem inInterval_zero_one_of_bool [Fact p.Prime] {x : ZMod p} (hx : x = 0 ∨ x = 1) :
    InInterval p x 0 1 := by
  haveI : Fact (1 < p) := ⟨prime_one_lt⟩
  rcases hx with rfl | rfl
  · exact ⟨by omega, prime_one_lt, by simp, by simp⟩
  · exact ⟨by omega, prime_one_lt, by rw [ZMod.val_one]; omega, by rw [ZMod.val_one]⟩

/-- `seedBounds p` is sound on every witness with `w 0 = 1`. -/
theorem seedBounds_sound [Fact p.Prime] {w : ℕ → ZMod p} (h0 : w 0 = 1) :
    BoundsSound w (Opt.Inline.seedBounds p) := by
  have hp1 : 1 < p := prime_one_lt
  haveI : Fact (1 < p) := ⟨hp1⟩
  intro k lo hi hget
  unfold Opt.Inline.seedBounds at hget
  rw [if_pos hp1] at hget
  rw [Std.HashMap.getElem?_insert] at hget
  split at hget
  · rename_i heq
    have hk : [(0, 1)] = k := beq_iff_eq.mp heq
    subst hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
    have hev : evalCoeffs w (unkey [(0, 1)]) = (1 : ZMod p) := by
      simp [unkey, evalCoeffs_eq_termsValue, termsValue, h0]
    rw [hev]
    exact ⟨le_rfl, hp1, by rw [ZMod.val_one], by rw [ZMod.val_one]⟩
  · rw [Std.HashMap.getElem?_insert] at hget
    split at hget
    · rename_i heq
      have hk : [] = k := beq_iff_eq.mp heq
      subst hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
      have hev : evalCoeffs w (unkey []) = (0 : ZMod p) := rfl
      rw [hev]
      exact ⟨le_rfl, by omega, by simp, by simp⟩
    · simp at hget

/-- Looking up `Opt.key L` in a sound `BoundsMap` yields `InInterval p (evalCoeffs w L) lo hi`. -/
theorem boundsSound_lookup [Fact p.Prime] {w : ℕ → ZMod p} {bounds : Opt.Inline.BoundsMap}
    (hb : BoundsSound w bounds) {L : Coefficients p} {lo hi : ℕ}
    (hget : bounds[Opt.key L]? = some (lo, hi)) :
    InInterval p (evalCoeffs w L) lo hi := by
  have h := hb (Opt.key L) lo hi hget
  rwa [unkey_key L] at h

/-- Inserting a sound interval preserves `BoundsSound`. -/
theorem insertBound_sound [Fact p.Prime] {w : ℕ → ZMod p} {bounds : Opt.Inline.BoundsMap}
    (hb : BoundsSound w bounds) {L : Coefficients p} {lo hi : ℕ}
    (hL : InInterval p (evalCoeffs w L) lo hi) :
    BoundsSound w (Opt.Inline.insertBound bounds L lo hi) := by
  unfold Opt.Inline.insertBound
  split
  · exact hb
  · dsimp only
    cases hprev : bounds[Opt.key (Opt.canonical L)]? with
    | none =>
      dsimp only
      split
      · intro k lo' hi' hget
        rw [Std.HashMap.getElem?_insert] at hget
        split at hget
        · rename_i heq
          have hk : Opt.key (Opt.canonical L) = k := beq_iff_eq.mp heq
          subst hk
          rw [unkey_key, evalCoeffs_canonical]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
          exact hL
        · exact hb k lo' hi' hget
      · exact hb
    | some pr =>
      obtain ⟨lo0, hi0⟩ := pr
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        intro k lo' hi' hget
        rw [Std.HashMap.getElem?_insert] at hget
        split at hget
        · rename_i heq
          have hk : Opt.key (Opt.canonical L) = k := beq_iff_eq.mp heq
          subst hk
          rw [unkey_key, evalCoeffs_canonical]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
          have hp0 := boundsSound_lookup hb hprev
          rw [evalCoeffs_canonical] at hp0
          exact ⟨hcond.1, hcond.2, max_le hp0.2.2.1 hL.2.2.1, le_min hp0.2.2.2 hL.2.2.2⟩
        · exact hb k lo' hi' hget
      · exact hb

/-- `hasNonzeroBound` forces `evalCoeffs w E ≠ 0`. -/
theorem hasNonzeroBound_ne_zero [Fact p.Prime] {w : ℕ → ZMod p} {bounds : Opt.Inline.BoundsMap}
    (hb : BoundsSound w bounds) {E : Coefficients p}
    (h : Opt.Inline.hasNonzeroBound bounds E = true) :
    evalCoeffs w E ≠ 0 := by
  unfold Opt.Inline.hasNonzeroBound at h
  dsimp only at h
  rcases Bool.or_eq_true_iff.mp h with hpos | hneg
  · cases hget : bounds[Opt.key (Opt.canonical E)]? with
    | none => rw [hget] at hpos; cases hpos
    | some pr =>
      obtain ⟨lo, hi⟩ := pr
      rw [hget] at hpos
      have hlo : 0 < lo := decide_eq_true_eq.mp hpos
      have hiE := boundsSound_lookup hb hget
      rw [evalCoeffs_canonical] at hiE
      intro hz
      have hval : (evalCoeffs w E).val = 0 := by rw [hz, ZMod.val_zero]
      have := hiE.2.2.1
      omega
  · cases hget : bounds[Opt.key (Opt.negated (Opt.canonical E))]? with
    | none => rw [hget] at hneg; cases hneg
    | some pr =>
      obtain ⟨lo, hi⟩ := pr
      rw [hget] at hneg
      have hlo : 0 < lo := decide_eq_true_eq.mp hneg
      have hiE := boundsSound_lookup hb hget
      rw [evalCoeffs_negated, evalCoeffs_canonical] at hiE
      intro hz
      have hval : (-evalCoeffs w E).val = 0 := by rw [hz, neg_zero, ZMod.val_zero]
      have := hiE.2.2.1
      omega

/-- `evalCombTerms` decomposes a linear combination into bounded positive and negative `ℕ` sums. -/
theorem evalCombTerms_spec [Fact p.Prime] {w : ℕ → ZMod p} {bounds : Opt.Inline.BoundsMap}
    (hb : BoundsSound w bounds) :
    ∀ {terms : List (ZMod p × Coefficients p)} {rhs : Coefficients p}
      {posLo posHi negLo negHi : ℕ},
      Opt.Inline.evalCombTerms bounds terms = some (rhs, posLo, posHi, negLo, negHi) →
      ∃ P N : ℕ,
        evalCoeffs w rhs = (P : ZMod p) - (N : ZMod p) ∧
        posLo ≤ P ∧ P ≤ posHi ∧ negLo ≤ N ∧ N ≤ negHi
  | [], rhs, posLo, posHi, negLo, negHi, h => by
    unfold Opt.Inline.evalCombTerms at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := by simpa using h
    exact ⟨0, 0, by simp [evalCoeffs_eq_termsValue, termsValue], le_rfl, le_rfl, le_rfl, le_rfl⟩
  | (c, L) :: rest, rhs, posLo, posHi, negLo, negHi, h => by
    unfold Opt.Inline.evalCombTerms at h
    dsimp only at h
    split at h
    · cases h
    · cases hget : bounds[Opt.key (Opt.canonical L)]? with
      | none => rw [hget] at h; cases h
      | some pr =>
        obtain ⟨lo, hi⟩ := pr
        rw [hget] at h
        cases hrest : Opt.Inline.evalCombTerms bounds rest with
        | none => rw [hrest] at h; cases h
        | some res =>
          obtain ⟨rhsRest, pLo, pHi, nLo, nHi⟩ := res
          rw [hrest] at h
          dsimp only at h
          obtain ⟨P, N, hevR, hp1, hp2, hn1, hn2⟩ := evalCombTerms_spec hb hrest
          have hL := boundsSound_lookup hb hget
          rw [evalCoeffs_canonical] at hL
          set v := (evalCoeffs w L).val
          have hvCast : (v : ZMod p) = evalCoeffs w L := ZMod.natCast_zmod_val _
          split at h
          · rename_i hpos
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := by simpa using h
            refine ⟨c.val * v + P, N, ?_, ?_, ?_, hn1, hn2⟩
            · rw [evalCoeffs_append, evalCoeffs_scaled, evalCoeffs_canonical, hevR]
              push_cast
              rw [ZMod.natCast_zmod_val, hvCast]
              ring
            · exact Nat.add_le_add (Nat.mul_le_mul_left _ hL.2.2.1) hp1
            · exact Nat.add_le_add (Nat.mul_le_mul_left _ hL.2.2.2) hp2
          · rename_i hneg
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := by simpa using h
            have hclt : c.val < p := c.val_lt
            have hnegC : ((p - c.val : ℕ) : ZMod p) = -c := by
              have hsum : ((p - c.val : ℕ) : ZMod p) + ((c.val : ℕ) : ZMod p) = 0 := by
                rw [← Nat.cast_add, Nat.sub_add_cancel hclt.le, ZMod.natCast_self]
              rw [ZMod.natCast_zmod_val] at hsum
              exact eq_neg_of_add_eq_zero_left hsum
            refine ⟨P, (p - c.val) * v + N, ?_, hp1, hp2, ?_, ?_⟩
            · rw [evalCoeffs_append, evalCoeffs_scaled, evalCoeffs_canonical, hevR]
              push_cast
              rw [hnegC, hvCast]
              ring
            · exact Nat.add_le_add (Nat.mul_le_mul_left _ hL.2.2.1) hn1
            · exact Nat.add_le_add (Nat.mul_le_mul_left _ hL.2.2.2) hn2

/-- `evalSqueezeTerms` expresses a nonnegative combination as a bounded `ℕ` sum vanishing only when all terms vanish. -/
theorem evalSqueezeTerms_spec [Fact p.Prime] {w : ℕ → ZMod p} {bounds : Opt.Inline.BoundsMap}
    (hb : BoundsSound w bounds) :
    ∀ {terms : List (ZMod p × Coefficients p)} {rhs : Coefficients p} {totalHi : ℕ},
      Opt.Inline.evalSqueezeTerms bounds terms = some (rhs, totalHi) →
      ∃ S : ℕ,
        evalCoeffs w rhs = (S : ZMod p) ∧
        S ≤ totalHi ∧
        (S = 0 → ∀ t ∈ terms, evalCoeffs w t.2 = 0)
  | [], rhs, totalHi, h => by
    unfold Opt.Inline.evalSqueezeTerms at h
    obtain ⟨rfl, rfl⟩ := by simpa using h
    exact ⟨0, by simp [evalCoeffs_eq_termsValue, termsValue], le_rfl,
      fun _ _ ht ↦ absurd ht List.not_mem_nil⟩
  | (c, L) :: rest, rhs, totalHi, h => by
    unfold Opt.Inline.evalSqueezeTerms at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hc0
      have hcPos : 0 < c.val := by
        have hne : c.val ≠ 0 := fun hz ↦ hc0 (beq_iff_eq.mpr hz)
        omega
      cases hget : bounds[Opt.key (Opt.canonical L)]? with
      | none => rw [hget] at h; cases h
      | some pr =>
        obtain ⟨lo, hi⟩ := pr
        rw [hget] at h
        cases hrest : Opt.Inline.evalSqueezeTerms bounds rest with
        | none => rw [hrest] at h; cases h
        | some res =>
          obtain ⟨rhsRest, hiRest⟩ := res
          rw [hrest] at h
          obtain ⟨rfl, rfl⟩ := by simpa using h
          obtain ⟨S, hevR, hSle, hSzero⟩ := evalSqueezeTerms_spec hb hrest
          have hL := boundsSound_lookup hb hget
          rw [evalCoeffs_canonical] at hL
          set v := (evalCoeffs w L).val
          have hvCast : (v : ZMod p) = evalCoeffs w L := ZMod.natCast_zmod_val _
          refine ⟨c.val * v + S, ?_, Nat.add_le_add (Nat.mul_le_mul_left _ hL.2.2.2) hSle, ?_⟩
          · rw [evalCoeffs_append, evalCoeffs_scaled, evalCoeffs_canonical, hevR]
            push_cast
            rw [ZMod.natCast_zmod_val, hvCast]
          · intro hzero t ht
            have hcv0 : c.val * v = 0 := by omega
            have hS0 : S = 0 := by omega
            rcases List.mem_cons.mp ht with rfl | ht'
            · have hv0 : v = 0 := (Nat.mul_eq_zero.mp hcv0).resolve_left (Nat.ne_of_gt hcPos)
              exact (ZMod.val_eq_zero _).mp hv0
            · exact hSzero hS0 t ht'

/-- Inserting `(0, 0)` bounds for vanishing terms preserves `BoundsSound`. -/
theorem insertZeroTerms_sound [Fact p.Prime] {w : ℕ → ZMod p} :
    ∀ {terms : List (ZMod p × Coefficients p)} {bounds : Opt.Inline.BoundsMap},
      BoundsSound w bounds →
      (∀ t ∈ terms, evalCoeffs w t.2 = 0) →
      BoundsSound w (Opt.Inline.insertZeroTerms bounds terms)
  | [], _, hb, _ => hb
  | (_, L) :: rest, bounds, hb, hzero => by
    unfold Opt.Inline.insertZeroTerms
    have hL0 : evalCoeffs w L = 0 := hzero _ List.mem_cons_self
    have hI : InInterval p (evalCoeffs w L) 0 0 := by
      rw [hL0]
      exact ⟨le_rfl, Nat.Prime.pos Fact.out, by simp, by simp⟩
    exact insertZeroTerms_sound (insertBound_sound hb hI)
      fun t ht ↦ hzero t (List.mem_cons_of_mem _ ht)

/-- One `IntervalStep` preserves `BoundsSound` on every witness satisfying non-excluded rows. -/
theorem applyIntervalStep_sound [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {excluded : Array Bool} {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (hrows : ∀ r q, r < rows.size → excluded[r]?.getD false = false → rows[r]? = some q → q.Holds w)
    {bounds : Opt.Inline.BoundsMap} (hb : BoundsSound w bounds)
    (step : Opt.Inline.IntervalStep p) :
    BoundsSound w (Opt.Inline.applyIntervalStep rows excluded bounds step) := by
  cases step with
  | boolForm r D =>
    unfold Opt.Inline.applyIntervalStep
    dsimp only
    split
    · exact hb
    · cases hr : Opt.Inline.rowAllowed rows excluded r with
      | none => exact hb
      | some q =>
        dsimp only
        split
        · rename_i hbit
          obtain ⟨hrlt, hex, hget⟩ := rowAllowed_spec hr
          have hbool := isBitFormRow_bool h0 hbit (hrows r q hrlt hex hget)
          exact insertBound_sound hb (inInterval_zero_one_of_bool hbool)
        · exact hb
  | isZeroFlag r1 r2 o =>
    unfold Opt.Inline.applyIntervalStep
    dsimp only
    split
    · exact hb
    · rename_i ho0
      have ho : 0 < o := by
        have hne : o ≠ 0 := fun hz ↦ ho0 (beq_iff_eq.mpr hz)
        omega
      cases hr1 : Opt.Inline.rowAllowed rows excluded r1 with
      | none => exact hb
      | some q1 =>
        cases hr2 : Opt.Inline.rowAllowed rows excluded r2 with
        | none => exact hb
        | some q2 =>
          dsimp only
          split
          · rename_i hiz
            unfold Opt.Inline.checkIsZeroPair at hiz
            cases hw : Opt.Inline.extractIsZeroWitness q1 q2 o with
            | none => rw [hw] at hiz; cases hiz
            | some wit =>
              obtain ⟨A, E, k1, k2⟩ := wit
              rw [hw] at hiz
              simp only [Bool.and_eq_true] at hiz
              obtain ⟨h1lt, h1ex, h1get⟩ := rowAllowed_spec hr1
              obtain ⟨h2lt, h2ex, h2get⟩ := rowAllowed_spec hr2
              have hf1 : Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q1) = 0 := by
                rw [eval_poly4_ofQuadratic h0, sub_eq_zero]
                exact hrows r1 q1 h1lt h1ex h1get
              have hf2 : Opt.Poly4.eval w (Opt.Poly4.ofQuadratic q2) = 0 := by
                rw [eval_poly4_ofQuadratic h0, sub_eq_zero]
                exact hrows r2 q2 h2lt h2ex h2get
              have hsq := isZeroPair_bool ho hiz.1.1.1 hiz.1.1.2 hiz.1.2 hiz.2 hf1 hf2
              have hbo : w o = 0 ∨ w o = 1 := by
                have hfac : w o * (w o - 1) = 0 := by linear_combination hsq
                rcases mul_eq_zero.mp hfac with hz | h1
                · exact Or.inl hz
                · exact Or.inr (sub_eq_zero.mp h1)
              have hev : evalCoeffs w ([(o, (1 : ZMod p))] : Coefficients p) = w o := by
                simp [evalCoeffs_eq_termsValue, termsValue]
              exact insertBound_sound hb (by rw [hev]; exact inInterval_zero_one_of_bool hbo)
          · exact hb
  | linearComb row? target terms =>
    unfold Opt.Inline.applyIntervalStep
    dsimp only
    cases hcomb : Opt.Inline.evalCombTerms bounds terms with
    | none => exact hb
    | some res =>
      obtain ⟨rhsRaw, posLo, posHi, negLo, negHi⟩ := res
      dsimp only
      split
      · exact hb
      · rename_i hcond
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          not_or, not_le, not_lt] at hcond
        have hnp : negHi ≤ posLo ∧ posHi < p := by omega
        obtain ⟨P, N, hevR, hp1, hp2, hn1, hn2⟩ := evalCombTerms_spec hb hcomb
        have hfinish : evalCoeffs w (Opt.canonical target) = evalCoeffs w rhsRaw →
            BoundsSound w (Opt.Inline.insertBound bounds (Opt.canonical target)
              (posLo - negHi) (posHi - negLo)) := by
          intro hTargetEqRhs
          have hNleP : N ≤ P := le_trans hn2 (le_trans hnp.1 hp1)
          have hsubCast : evalCoeffs w (Opt.canonical target) = ((P - N : ℕ) : ZMod p) := by
            rw [hTargetEqRhs, hevR, Nat.cast_sub hNleP]
          have hsubLt : P - N < p := lt_of_le_of_lt (Nat.sub_le P N) (lt_of_le_of_lt hp2 hnp.2)
          have hval : (evalCoeffs w (Opt.canonical target)).val = P - N := by
            rw [hsubCast, ZMod.val_natCast_of_lt hsubLt]
          exact insertBound_sound hb
            ⟨by omega, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
        cases row? with
        | none =>
          dsimp only
          split
          · rename_i hokEq
            exact hfinish (by rw [eq_of_coeffsEq hokEq, evalCoeffs_canonical])
          · exact hb
        | some r =>
          dsimp only
          split
          · rename_i hokEq
            cases hr : Opt.Inline.rowAllowed rows excluded r with
            | none => rw [hr] at hokEq; cases hokEq
            | some qr =>
              rw [hr] at hokEq
              dsimp only at hokEq
              cases hlin : Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
              | none => rw [hlin] at hokEq; cases hokEq
              | some Lr =>
                rw [hlin] at hokEq
                dsimp only at hokEq
                obtain ⟨hrlt, hex, hget⟩ := rowAllowed_spec hr
                have hqr := hrows r qr hrlt hex hget
                have hLr0 : evalCoeffs w (Opt.canonical Lr) = 0 := by
                  rw [evalCoeffs_canonical, evalCoeffs_eq_termsValue,
                    termsValue_linearForm? h0 hlin, termsValue_canonical, termsValue_canonical]
                  rw [NormalQuadratic.Holds, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
                    evalCoeffs_eq_termsValue] at hqr
                  exact sub_eq_zero.mpr hqr
                have hdiff0 := evalCoeffs_eq_zero_of_coeffsProportional hokEq hLr0
                rw [evalCoeffs_canonical, evalCoeffs_append, evalCoeffs_negated,
                  evalCoeffs_canonical, evalCoeffs_canonical] at hdiff0
                exact hfinish (by rw [evalCoeffs_canonical]; exact eq_of_sub_eq_zero (by linear_combination hdiff0))
          · exact hb
  | mulBound r target k negA negB =>
    unfold Opt.Inline.applyIntervalStep
    dsimp only
    split
    · exact hb
    · rename_i hkCond
      cases hr : Opt.Inline.rowAllowed rows excluded r with
      | none => exact hb
      | some q =>
        dsimp only
        set cA := if negA then Opt.negated (Opt.canonical q.A) else Opt.canonical q.A
        set cB := if negB then Opt.negated (Opt.canonical q.B) else Opt.canonical q.B
        set cC := if negA != negB then Opt.negated (Opt.canonical q.C) else Opt.canonical q.C
        cases hA : bounds[Opt.key cA]? with
        | none => exact hb
        | some prA =>
          cases hB : bounds[Opt.key cB]? with
          | none => exact hb
          | some prB =>
            obtain ⟨lo1, hi1⟩ := prA
            obtain ⟨lo2, hi2⟩ := prB
            dsimp only
            split
            · rename_i hcheck
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
              obtain ⟨hrlt, hex, hget⟩ := rowAllowed_spec hr
              have hq := hrows r q hrlt hex hget
              have hprod : evalCoeffs w cA * evalCoeffs w cB = evalCoeffs w cC := by
                have hq' : evalCoeffs w (Opt.canonical q.A) * evalCoeffs w (Opt.canonical q.B) =
                    evalCoeffs w (Opt.canonical q.C) := by
                  rw [evalCoeffs_canonical, evalCoeffs_canonical, evalCoeffs_canonical]
                  exact hq
                cases negA <;> cases negB <;> simp [cA, cB, cC, evalCoeffs_negated, hq']
              have hiA := boundsSound_lookup hb hA
              have hiB := boundsSound_lookup hb hB
              have hevT : evalCoeffs w (Opt.canonical target) =
                  ((k.val * ((evalCoeffs w cA).val * (evalCoeffs w cB).val) : ℕ) : ZMod p) := by
                rw [eq_of_coeffsEq hcheck.1, evalCoeffs_scaled, ← hprod]
                push_cast
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              have hmulLo : lo1 * lo2 ≤ (evalCoeffs w cA).val * (evalCoeffs w cB).val :=
                Nat.mul_le_mul hiA.2.2.1 hiB.2.2.1
              have hmulHi : (evalCoeffs w cA).val * (evalCoeffs w cB).val ≤ hi1 * hi2 :=
                Nat.mul_le_mul hiA.2.2.2 hiB.2.2.2
              have hltP : k.val * ((evalCoeffs w cA).val * (evalCoeffs w cB).val) < p :=
                lt_of_le_of_lt (Nat.mul_le_mul_left _ hmulHi) hcheck.2
              have hval : (evalCoeffs w (Opt.canonical target)).val =
                  k.val * ((evalCoeffs w cA).val * (evalCoeffs w cB).val) := by
                rw [hevT, ZMod.val_natCast_of_lt hltP]
              exact insertBound_sound hb
                ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul hiA.1 hiB.1), hcheck.2,
                  by rw [hval]; exact Nat.mul_le_mul_left _ hmulLo,
                  by rw [hval]; exact Nat.mul_le_mul_left _ hmulHi⟩
            · exact hb
  | zeroSumSqueeze r terms =>
    unfold Opt.Inline.applyIntervalStep
    dsimp only
    cases hr : Opt.Inline.rowAllowed rows excluded r with
    | none => exact hb
    | some qr =>
      dsimp only
      cases hlin : Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
      | none => exact hb
      | some Lr =>
        dsimp only
        cases hsq : Opt.Inline.evalSqueezeTerms bounds terms with
        | none => exact hb
        | some res =>
          obtain ⟨rhsRaw, totalHi⟩ := res
          dsimp only
          split
          · rename_i hcheck
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
            obtain ⟨hrlt, hex, hget⟩ := rowAllowed_spec hr
            have hqr := hrows r qr hrlt hex hget
            have hLr0 : evalCoeffs w (Opt.canonical Lr) = 0 := by
              rw [evalCoeffs_canonical, evalCoeffs_eq_termsValue,
                termsValue_linearForm? h0 hlin, termsValue_canonical, termsValue_canonical]
              rw [NormalQuadratic.Holds, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
                evalCoeffs_eq_termsValue] at hqr
              exact sub_eq_zero.mpr hqr
            have hrhs0 := evalCoeffs_eq_zero_of_coeffsProportional hcheck.2 hLr0
            rw [evalCoeffs_canonical] at hrhs0
            obtain ⟨S, hevS, hSle, hSzero⟩ := evalSqueezeTerms_spec hb hsq
            have hSlt : S < p := lt_of_le_of_lt hSle hcheck.1
            have hS0 : S = 0 := by
              have hval : ((S : ZMod p)).val = 0 := by
                rw [← hevS, hrhs0, ZMod.val_zero]
              rwa [ZMod.val_natCast_of_lt hSlt] at hval
            exact insertZeroTerms_sound hb (hSzero hS0)
          · exact hb

/-- Evaluating any `IntervalCert` over non-excluded holding rows yields sound bounds. -/
theorem evalIntervalCert_sound [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {excluded : Array Bool} {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (hrows : ∀ r q, r < rows.size → excluded[r]?.getD false = false → rows[r]? = some q → q.Holds w)
    (cert : Opt.Inline.IntervalCert p) :
    BoundsSound w (Opt.Inline.evalIntervalCert rows excluded cert) := by
  unfold Opt.Inline.evalIntervalCert
  exact foldIdx_inv (BoundsSound w) (seedBounds_sound h0)
    fun i _ bounds hb ↦ applyIntervalStep_sound h0 hrows hb cert[i]

/-! ### Binary decomposition narrowing and reconstruction lemmas -/

/-- Natural weighted sum of digit values starting at power `t`. -/
def sumDigitsNat [Fact p.Prime] (w : ℕ → ZMod p) : ℕ → List (Coefficients p) → ℕ
  | _, [] => 0
  | t, D :: rest => 2 ^ t * (evalCoeffs w D).val + sumDigitsNat w (t + 1) rest

/-- Every bit-bounded digit list sums in `ℕ` below `2 ^ (t + ds.length)` and matches `sumDigitsAux`. -/
theorem sumDigitsNat_spec [Fact p.Prime] {w : ℕ → ZMod p} {bounds : Opt.Inline.BoundsMap}
    (hb : BoundsSound w bounds) :
    ∀ (t : ℕ) (ds : List (Coefficients p)),
      Opt.Inline.allDigitsBit bounds ds = true →
      evalCoeffs w (Opt.Inline.sumDigitsAux t ds) = ((sumDigitsNat w t ds : ℕ) : ZMod p) ∧
      sumDigitsNat w t ds + 2 ^ t ≤ 2 ^ (t + ds.length)
  | t, [], _ => by
    simp [Opt.Inline.sumDigitsAux, sumDigitsNat, evalCoeffs_eq_termsValue, termsValue]
  | t, D :: rest, hall => by
    unfold Opt.Inline.allDigitsBit at hall
    cases hget : bounds[Opt.key (Opt.canonical D)]? with
    | none => rw [hget] at hall; cases hall
    | some pr =>
      obtain ⟨lo, hi⟩ := pr
      rw [hget] at hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      obtain ⟨hevR, hleR⟩ := sumDigitsNat_spec hb (t + 1) rest hall.2
      have hD := boundsSound_lookup hb hget
      rw [evalCoeffs_canonical] at hD
      have hdv : (evalCoeffs w D).val ≤ 1 := le_trans hD.2.2.2 hall.1
      refine ⟨?_, ?_⟩
      · unfold Opt.Inline.sumDigitsAux sumDigitsNat
        rw [evalCoeffs_append, evalCoeffs_scaled, evalCoeffs_canonical, hevR]
        push_cast
        rw [ZMod.natCast_zmod_val]
      · unfold sumDigitsNat
        have hpow1 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; omega
        have hpow2 : t + (D :: rest).length = (t + 1) + rest.length := by simp; omega
        rw [hpow2]
        have hmul : 2 ^ t * (evalCoeffs w D).val ≤ 2 ^ t := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdv with h | h <;> simp [h]
        omega

/-- If `hasHighDigit D w' t ds` holds and `sumDigitsNat w t ds < 2 ^ w'`, then `evalCoeffs w D = 0`. -/
theorem hasHighDigit_eval_eq_zero [Fact p.Prime] {w : ℕ → ZMod p} {D : Coefficients p} {w' : ℕ} :
    ∀ (t : ℕ) (ds : List (Coefficients p)),
      Opt.Inline.hasHighDigit D w' t ds = true →
      sumDigitsNat w t ds < 2 ^ w' →
      evalCoeffs w D = 0
  | _, [], h, _ => by cases h
  | t, dt :: rest, h, hlt => by
    unfold Opt.Inline.hasHighDigit at h
    unfold sumDigitsNat at hlt
    rcases Bool.or_eq_true_iff.mp h with hcur | htail
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcur
      have heq := eq_of_coeffsEq hcur.2
      have hpow : 2 ^ w' ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hcur.1
      have hterm : 2 ^ t * (evalCoeffs w dt).val < 2 ^ t := by omega
      have hv0 : (evalCoeffs w dt).val = 0 := by
        by_contra hne
        have hge : 1 ≤ (evalCoeffs w dt).val := by omega
        have : 2 ^ t ≤ 2 ^ t * (evalCoeffs w dt).val := by
          simpa using Nat.mul_le_mul_left (2 ^ t) hge
        omega
      rw [heq, evalCoeffs_canonical]
      exact (ZMod.val_eq_zero _).mp hv0
    · exact hasHighDigit_eval_eq_zero (t + 1) rest htail (by omega)

/-- Under a valid `BinDecomp` with `expr.val < 2 ^ w'`, any high digit `t ≥ w'` vanishes. -/
theorem binDecomp_high_zero [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {excluded : Array Bool} {w : ℕ → ZMod p} (h0 : w 0 = 1)
    (hrows : ∀ r q, r < rows.size → excluded[r]?.getD false = false → rows[r]? = some q → q.Holds w)
    {bounds : Opt.Inline.BoundsMap} (hb : BoundsSound w bounds)
    {decomp : Opt.Inline.BinDecomp p} {D : Coefficients p} {w' : ℕ}
    (hchk : Opt.Inline.checkBinDecomp rows excluded bounds decomp = true)
    (hexpr : (evalCoeffs w (Opt.canonical decomp.expr)).val < 2 ^ w')
    (hhigh : Opt.Inline.hasHighDigit D w' 0 decomp.digits.toList = true) :
    evalCoeffs w D = 0 := by
  unfold Opt.Inline.checkBinDecomp at hchk
  split at hchk
  · cases hchk
  · rename_i hwp
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      not_or, not_not] at hwp
    have hpowP : 2 ^ decomp.width ≤ p := hwp.1
    have hsz : decomp.digits.size = decomp.width := hwp.2
    split at hchk
    · cases hchk
    · rename_i hall
      have hallTrue : Opt.Inline.allDigitsBit bounds decomp.digits.toList = true :=
        Bool.eq_true_of_not_eq_false (by simpa using hall)
      obtain ⟨hevSum, hleSum⟩ := sumDigitsNat_spec hb 0 decomp.digits.toList hallTrue
      have hSumLt : sumDigitsNat w 0 decomp.digits.toList < 2 ^ decomp.width := by
        have hlen : decomp.digits.toList.length = decomp.width := by simp [hsz]
        rw [Nat.zero_add, hlen, pow_zero] at hleSum
        omega
      have heqExpr : evalCoeffs w (Opt.canonical decomp.expr) =
          evalCoeffs w (Opt.Inline.decompSum decomp) := by
        dsimp only at hchk
        cases hrc : decomp.recompRow with
        | none =>
          rw [hrc] at hchk
          dsimp only at hchk
          rw [eq_of_coeffsEq hchk]
        | some r =>
          rw [hrc] at hchk
          dsimp only at hchk
          cases hr : Opt.Inline.rowAllowed rows excluded r with
          | none => rw [hr] at hchk; cases hchk
          | some qr =>
            rw [hr] at hchk
            dsimp only at hchk
            cases hlin : Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
            | none => rw [hlin] at hchk; cases hchk
            | some Lr =>
              rw [hlin] at hchk
              dsimp only at hchk
              obtain ⟨hrlt, hex, hget⟩ := rowAllowed_spec hr
              have hqr := hrows r qr hrlt hex hget
              have hLr0 : evalCoeffs w (Opt.canonical Lr) = 0 := by
                rw [evalCoeffs_canonical, evalCoeffs_eq_termsValue,
                  termsValue_linearForm? h0 hlin, termsValue_canonical, termsValue_canonical]
                rw [NormalQuadratic.Holds, evalCoeffs_eq_termsValue, evalCoeffs_eq_termsValue,
                  evalCoeffs_eq_termsValue] at hqr
                exact sub_eq_zero.mpr hqr
              have hdiff0 := evalCoeffs_eq_zero_of_coeffsProportional hchk hLr0
              rw [evalCoeffs_canonical, evalCoeffs_append, evalCoeffs_negated] at hdiff0
              exact (eq_of_sub_eq_zero (by linear_combination hdiff0)).symm
      have hevExpr : evalCoeffs w (Opt.canonical decomp.expr) =
          ((sumDigitsNat w 0 decomp.digits.toList : ℕ) : ZMod p) := by
        rw [heqExpr, Opt.Inline.decompSum, evalCoeffs_canonical, hevSum]
      have hvalEq : (evalCoeffs w (Opt.canonical decomp.expr)).val =
          sumDigitsNat w 0 decomp.digits.toList := by
        rw [hevExpr, ZMod.val_natCast_of_lt (lt_of_lt_of_le hSumLt hpowP)]
      rw [hvalEq] at hexpr
      exact hasHighDigit_eval_eq_zero 0 decomp.digits.toList hhigh hexpr

/-- Shifted binary recomposition sum in `ℕ` from bit `t` for `n` bits. -/
def sumBitsNat (v : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | t, n + 1 => 2 ^ t * (v / 2 ^ t % 2) + sumBitsNat v (t + 1) n

/-- Binary recomposition of `n` shifted bits recovers `2 ^ t * ((v / 2 ^ t) % 2 ^ n)`. -/
theorem sumBitsNat_eq (v : ℕ) : ∀ (n t : ℕ),
    sumBitsNat v t n = 2 ^ t * ((v / 2 ^ t) % 2 ^ n)
  | 0, t => by simp [sumBitsNat, Nat.mod_one]
  | n + 1, t => by
    unfold sumBitsNat
    rw [sumBitsNat_eq v n (t + 1)]
    have hdiv : v / 2 ^ (t + 1) = (v / 2 ^ t) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv]
    set q := v / 2 ^ t
    have hmod : q % 2 ^ (n + 1) = q % 2 + 2 * ((q / 2) % 2 ^ n) := by
      have h1 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
      have h2 : q / 2 = 2 ^ n * ((q / 2) / 2 ^ n) + (q / 2) % 2 ^ n :=
        (Nat.div_add_mod (q / 2) (2 ^ n)).symm
      have hlt1 : q % 2 < 2 := Nat.mod_lt q (by omega)
      have hlt2 : (q / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt (q / 2) (Nat.pow_pos (by omega))
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
      have hremLt : q % 2 + 2 * ((q / 2) % 2 ^ n) < 2 ^ (n + 1) := by omega
      have hqEq : q = (q % 2 + 2 * ((q / 2) % 2 ^ n)) + 2 ^ (n + 1) * ((q / 2) / 2 ^ n) := by
        calc q = 2 * (q / 2) + q % 2 := h1
          _ = 2 * (2 ^ n * ((q / 2) / 2 ^ n) + (q / 2) % 2 ^ n) + q % 2 := by rw [← h2]
          _ = (q % 2 + 2 * ((q / 2) % 2 ^ n)) + 2 ^ (n + 1) * ((q / 2) / 2 ^ n) := by
            rw [hpow]; ring
      conv_lhs => rw [hqEq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hremLt]
    rw [hmod, pow_succ]
    ring

/-- Binary recomposition of `n` bits recovers `v` whenever `v < 2 ^ n`. -/
theorem sumBitsNat_zero_eq {v n : ℕ} (hv : v < 2 ^ n) : sumBitsNat v 0 n = v := by
  rw [sumBitsNat_eq, pow_zero, Nat.div_one, one_mul, Nat.mod_eq_of_lt hv]

/-- `2 ^ k` is nonzero in `ZMod p` whenever `k < width` and `2 ^ width ≤ p`. -/
theorem two_pow_ne_zero_of_le_prime [Fact p.Prime] {k width : ℕ}
    (hk : k < width) (hwp : 2 ^ width ≤ p) :
    ((2 : ZMod p) ^ k) ≠ 0 := by
  have hlt1 : 2 ^ k < 2 ^ width := Nat.pow_lt_pow_right (by omega) hk
  have hltP : 2 ^ k < p := lt_of_lt_of_le hlt1 hwp
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  intro hz
  have hval : ((2 ^ k : ℕ) : ZMod p).val = 0 := by
    have : ((2 ^ k : ℕ) : ZMod p) = (2 : ZMod p) ^ k := by push_cast; rfl
    rw [this, hz, ZMod.val_zero]
  rw [ZMod.val_natCast_of_lt hltP] at hval
  omega

/-- `applyBitSlots` preserves wires not listed in `slots`. -/
theorem applyBitSlots_of_not_mem [Fact p.Prime] (v : ℕ) (w : ℕ → ZMod p) :
    ∀ (slots : List (ℕ × ℕ)) {i : ℕ}, (∀ pr ∈ slots, pr.1 ≠ i) →
      Opt.Inline.applyBitSlots v w slots i = w i
  | [], _, _ => rfl
  | (wire, t) :: rest, i, hne => by
    unfold Opt.Inline.applyBitSlots
    have hne1 : i ≠ wire := (hne (wire, t) List.mem_cons_self).symm
    rw [Function.update_of_ne hne1]
    exact applyBitSlots_of_not_mem v w rest fun pr hp ↦ hne pr (List.mem_cons_of_mem _ hp)

/-- `applyBitSlots` assigns `((v / 2 ^ t % 2 : ℕ) : ZMod p)` to each distinct wire `(wire, t)` in `slots`. -/
theorem applyBitSlots_of_mem [Fact p.Prime] (v : ℕ) (w : ℕ → ZMod p) :
    ∀ {slots : List (ℕ × ℕ)}, (slots.map Prod.fst).Nodup →
      ∀ {wire t : ℕ}, (wire, t) ∈ slots →
        Opt.Inline.applyBitSlots v w slots wire = (((v / 2 ^ t % 2 : ℕ)) : ZMod p)
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (w0, t0) :: rest, hnd, wire, t, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold Opt.Inline.applyBitSlots
    rcases List.mem_cons.mp hmem with heq | htail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Function.update_self]
    · have hne : wire ≠ w0 := by
        intro heq
        subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(wire, t), htail, rfl⟩)
      rw [Function.update_of_ne hne]
      exact applyBitSlots_of_mem v w hnd.2 htail

/-- `checkBitSlots` guarantees auxiliary bounds, distinct wires and disjointness from `exprC`. -/
theorem checkBitSlots_spec [Fact p.Prime] {numInputs numWires width : ℕ} {exprC : Coefficients p} :
    ∀ (seen : List ℕ) (slots : List (ℕ × ℕ)),
      Opt.Inline.checkBitSlots numInputs numWires width exprC seen slots = true →
      (slots.map Prod.fst).Nodup ∧
      (∀ w ∈ seen, ∀ pr ∈ slots, pr.1 ≠ w) ∧
      (∀ pr ∈ slots, numInputs < pr.1 ∧ pr.1 < numWires ∧ pr.2 < width ∧
        ∀ term ∈ exprC, term.1 ≠ pr.1)
  | _, [], _ =>
    ⟨List.nodup_nil, fun _ _ _ h ↦ absurd h List.not_mem_nil,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | seen, (wire, t) :: rest, h => by
    unfold Opt.Inline.checkBitSlots at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hgt, hlt⟩, htw⟩, hnotSeen⟩, hnotExpr⟩, hrest⟩ := h
    have hnotMem : wire ∉ seen := fun hm ↦ by
      have ht : seen.contains wire = true := List.contains_iff_mem.mpr hm
      rw [ht] at hnotSeen
      cases hnotSeen
    obtain ⟨hndR, hdisjR, hmemR⟩ := checkBitSlots_spec (wire :: seen) rest hrest
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hndR⟩
      obtain ⟨pr, hpr, hpeq⟩ := List.mem_map.mp hmem
      exact hdisjR wire List.mem_cons_self pr hpr hpeq
    · intro w hw pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · intro heq; subst heq; exact hnotMem hw
      · exact hdisjR w (List.mem_cons_of_mem _ hw) pr hpr'
    · intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · exact ⟨hgt, hlt, htw, fun term ht heq ↦ hnotExpr term ht heq⟩
      · exact hmemR pr hpr'

/-- Under `checkForm1Slots`, `sumDigitsAux` evaluates to `sumBitsNat v t ds.length` on `applyBitSlots`. -/
theorem checkForm1Slots_eval [Fact p.Prime] {v : ℕ} {w' : ℕ → ZMod p} :
    ∀ (t : ℕ) (bs : List (ℕ × ℕ)) (ds : List (Coefficients p)),
      Opt.Inline.checkForm1Slots t bs ds = true →
      (∀ pr ∈ bs, w' pr.1 = (((v / 2 ^ pr.2 % 2 : ℕ)) : ZMod p)) →
      evalCoeffs w' (Opt.Inline.sumDigitsAux t ds) = ((sumBitsNat v t ds.length : ℕ) : ZMod p)
  | t, [], [], _, _ => by
    simp [Opt.Inline.sumDigitsAux, sumBitsNat, evalCoeffs_eq_termsValue, termsValue]
  | _, [], _ :: _, h, _ => by cases h
  | _, _ :: _, [], h, _ => by cases h
  | t, (wire, ts) :: bs, D :: ds, h, hw => by
    unfold Opt.Inline.checkForm1Slots at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hts, hDeq⟩, hrest⟩ := h
    subst ts
    have hD := eq_of_coeffsEq hDeq
    have hih := checkForm1Slots_eval (t + 1) bs ds hrest
      fun pr hpr ↦ hw pr (List.mem_cons_of_mem _ hpr)
    have hww : w' wire = (((v / 2 ^ t % 2 : ℕ)) : ZMod p) := hw (wire, t) List.mem_cons_self
    unfold Opt.Inline.sumDigitsAux
    rw [List.length_cons]
    unfold sumBitsNat
    rw [evalCoeffs_append, evalCoeffs_scaled, hD, hih]
    have h1 : evalCoeffs w' ([(wire, (1 : ZMod p))] : Coefficients p) = w' wire := by
      simp [evalCoeffs_eq_termsValue, termsValue]
    rw [h1, hww]
    push_cast
    rfl

/-- Under `checkForm2Slots`, `sumDigitsAux` matches `sumBitsNat` except at digit `k` (`D_k`). -/
theorem checkForm2Slots_eval [Fact p.Prime] {v : ℕ} {w' : ℕ → ZMod p} :
    ∀ (t k : ℕ) (bs : List (ℕ × ℕ)) (ds : List (Coefficients p)) (Dk : Coefficients p),
      Opt.Inline.checkForm2Slots t k bs ds = some Dk →
      (∀ pr ∈ bs, w' pr.1 = (((v / 2 ^ pr.2 % 2 : ℕ)) : ZMod p)) →
      evalCoeffs w' (Opt.Inline.sumDigitsAux t ds) - (2 : ZMod p) ^ k * evalCoeffs w' Dk =
        ((sumBitsNat v t ds.length : ℕ) : ZMod p) -
          (2 : ZMod p) ^ k * (((v / 2 ^ k % 2 : ℕ)) : ZMod p)
  | _, _, _, [], _, h, _ => by unfold Opt.Inline.checkForm2Slots at h; cases h
  | t, k, bs, D :: ds, Dk, h, hw => by
    unfold Opt.Inline.checkForm2Slots at h
    split at h
    · rename_i htk
      have hteq : t = k := beq_iff_eq.mp htk
      subst hteq
      split at h
      · rename_i hf1
        obtain rfl := Option.some.inj h
        have hih := checkForm1Slots_eval (t + 1) bs ds hf1 hw
        unfold Opt.Inline.sumDigitsAux
        rw [List.length_cons]
        unfold sumBitsNat
        rw [evalCoeffs_append, evalCoeffs_scaled, hih]
        push_cast
        ring
      · cases h
    · cases bs with
      | nil => cases h
      | cons pr bs' =>
        obtain ⟨wire, ts⟩ := pr
        dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hts, hDeq⟩ := hc
          subst ts
          have hD := eq_of_coeffsEq hDeq
          have hih := checkForm2Slots_eval (t + 1) k bs' ds Dk h
            fun p' hp' ↦ hw p' (List.mem_cons_of_mem _ hp')
          have hww : w' wire = (((v / 2 ^ t % 2 : ℕ)) : ZMod p) := hw (wire, t) List.mem_cons_self
          unfold Opt.Inline.sumDigitsAux
          rw [List.length_cons]
          unfold sumBitsNat
          rw [evalCoeffs_append, evalCoeffs_scaled, hD]
          have h1 : evalCoeffs w' ([(wire, (1 : ZMod p))] : Coefficients p) = w' wire := by
            simp [evalCoeffs_eq_termsValue, termsValue]
          rw [h1, hww]
          push_cast
          linear_combination hih
        · cases h

end Clap.SoundComplete
