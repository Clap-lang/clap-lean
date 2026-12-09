import Clap.SoundComplete.Stages.Lowering

/-! S7, the R1CS and its witness. The constraints are the rows, and the witness holds the trace at
each wire's label. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

variable {p : ℕ}

/-- The value of wire `i` in the witness, 0 past its elements. -/
def wireValue (p : ℕ) (wt : Witness) (i : ℕ) : ZMod p := ((wt.elements[i]?.getD 0 : ℕ) : ZMod p)

/-! ### The constraints of the rows -/

/-- `evalCoeffs` is the sum of each coefficient times the value of its wire. -/
theorem evalCoeffs_eq_sum [Fact p.Prime] (ρ : ℕ → ZMod p) (a : Coefficients p) :
    evalCoeffs ρ a = (a.map fun x ↦ x.2 * ρ x.1).sum := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [evalCoeffs, ih]

/-- A successful `mapM` maps each element to its output by `f`. -/
theorem mapM_ok_forall₂ {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {out : List β}, l.mapM f = .ok out → List.Forall₂ (fun x y ↦ f x = .ok y) l out
  | [], out, h => by
    cases h
    exact .nil
  | x :: xs, out, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error e => rw [hxs] at h; cases h
      | ok ys =>
        rw [hxs] at h
        cases h
        exact .cons hx (mapM_ok_forall₂ hxs)

/-- A successful `coefficientsToTerms` keeps each wire and value, and every wire fits 32 bits. -/
theorem coefficientsToTerms_ok {a : Coefficients p} {terms : Array (UInt32 × ℕ)}
    (h : coefficientsToTerms a = .ok terms) :
    terms.toList = a.map (fun x ↦ (UInt32.ofNat x.1, x.2.val)) ∧ ∀ x ∈ a, x.1 < UInt32.size := by
  unfold coefficientsToTerms at h
  rw [List.mapM_toArray] at h
  obtain ⟨out, hm, rfl⟩ := except_map_eq_ok.mp h
  have h₂ := mapM_ok_forall₂ hm
  clear hm h
  induction h₂ with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨i, v⟩ := x
    simp only [checked32] at hxy
    split at hxy
    · rename_i hi
      cases hxy
      obtain ⟨ih₁, ih₂⟩ := ih
      refine ⟨by simp_all, ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hi
      · exact ih₂ z hz
    · cases hxy

/-- The terms of `a` evaluate under `w` to the value of `a`. -/
theorem lc_eq_evalCoeffs [Fact p.Prime] {a : Coefficients p} {terms : Array (UInt32 × ℕ)}
    (h : coefficientsToTerms a = .ok terms) (w : ℕ → ZMod p) : lc w terms = evalCoeffs w a := by
  obtain ⟨hl, hlt⟩ := coefficientsToTerms_ok h
  unfold lc
  rw [hl, evalCoeffs_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  simp only [Function.comp_apply, ZMod.natCast_val, ZMod.cast_id', id_eq,
    UInt32.toNat_ofNat_of_lt' (hlt x hx)]

/-- The constraint of a row holds the terms of its three sides. -/
theorem quadraticToConstraint_ok {q : NormalQuadratic p} {c : Constraint}
    (h : quadraticToConstraint q = .ok c) :
    coefficientsToTerms q.A = .ok c.termsA ∧ coefficientsToTerms q.B = .ok c.termsB ∧
      coefficientsToTerms q.C = .ok c.termsC := by
  unfold quadraticToConstraint at h
  obtain ⟨a, ha, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨b, hb, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨c', hc, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, _, h⟩ := except_bind_eq_ok.mp h
  cases h
  exact ⟨ha, hb, hc⟩

/-- From an accumulator with the constraints of the first `i` rows, `rowsToConstraints` gives the
constraint of every row. -/
theorem rowsToConstraints_ok (rows : Array (NormalQuadratic p)) (i : ℕ)
    (acc out : Array Constraint) (h : rowsToConstraints rows i acc = .ok out) (hacc : acc.size = i)
    (hspec : ∀ (j : ℕ) c, acc[j]? = some c →
      ∃ q, rows[j]? = some q ∧ quadraticToConstraint q = .ok c)
    (hi : i ≤ rows.size) :
    out.size = rows.size ∧ ∀ (j : ℕ) c, out[j]? = some c →
      ∃ q, rows[j]? = some q ∧ quadraticToConstraint q = .ok c := by
  fun_induction rowsToConstraints rows i acc
  case case1 j acc hj c hc ih =>
    refine ih h (by simp [hacc]) ?_ (by omega)
    intro k c' hk
    rw [Array.getElem?_push] at hk
    split at hk
    · rename_i hkj
      cases hk
      exact ⟨rows[j], by simp [hkj, hacc, hj], hc⟩
    · exact hspec k c' hk
  case case2 => cases h
  case case3 j acc hj =>
    cases h
    exact ⟨by omega, hspec⟩

/-- `checked32 n` gives `x` exactly when `n` fits 32 bits and `x` is `n`. -/
theorem checked32_eq_ok {n : ℕ} {x : UInt32} :
    checked32 n = .ok x ↔ n < UInt32.size ∧ UInt32.ofNat n = x := by
  unfold checked32
  split <;> simp only [Except.ok.injEq, reduceCtorEq, true_and, false_and, *]

/-- When `rowsToR1CS` succeeds, the counts fit 32 bits and the R1CS holds the rows' constraints, the
header fields and the label map. -/
theorem rowsToR1CS_ok {rows : Array (NormalQuadratic p)} {nPub nPrv numWires nLabels : ℕ}
    {label : ℕ → ℕ} {r : R1CSv1} (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) :
    numWires < UInt32.size ∧ nPub < UInt32.size ∧ nPrv < UInt32.size ∧
      rowsToConstraints rows 0 (.emptyWithCapacity rows.size) = .ok r.constraints ∧
      r.header.prime = p ∧ r.header.nPubOut = 0 ∧ r.header.nWires = UInt32.ofNat numWires ∧
      r.header.nPubIn = UInt32.ofNat nPub ∧ r.header.nPrvIn = UInt32.ofNat nPrv ∧
      r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label) := by
  unfold rowsToR1CS at h
  obtain ⟨nW, hW, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨nP, hP, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨nV, hV, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨cs, hcs, h⟩ := except_bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := except_bind_eq_ok.mp h
  cases h
  obtain ⟨hW', rfl⟩ := checked32_eq_ok.mp hW
  obtain ⟨hP', rfl⟩ := checked32_eq_ok.mp hP
  obtain ⟨hV', rfl⟩ := checked32_eq_ok.mp hV
  exact ⟨hW', hP', hV', hcs, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The row check -/

/-- In `ZMod p`, the fold of `evalTerms` is its start plus the sum of the terms. -/
theorem foldl_evalTerms_cast (w : Array ℕ) (l : List (UInt32 × ℕ)) (acc : ℕ) :
    ((l.foldl (fun acc (x : UInt32 × ℕ) ↦ (acc + x.2 * w[x.1.toNat]?.getD 0) % p) acc : ℕ) :
      ZMod p) =
      acc + (l.map fun x ↦ (x.2 : ZMod p) * ((w[x.1.toNat]?.getD 0 : ℕ) : ZMod p)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, List.map_cons,
      List.sum_cons]
    ring

/-- The fold of `evalTerms` stays below `p`. -/
theorem foldl_evalTerms_lt [Fact p.Prime] (w : Array ℕ) (l : List (UInt32 × ℕ)) (acc : ℕ)
    (h : acc < p) :
    l.foldl (fun acc (x : UInt32 × ℕ) ↦ (acc + x.2 * w[x.1.toNat]?.getD 0) % p) acc < p := by
  induction l generalizing acc with
  | nil => exact h
  | cons x xs ih => exact ih _ (Nat.mod_lt _ (Nat.Prime.pos Fact.out))

/-- In `ZMod p`, `evalTerms` over the witness is `lc` of its wire values. -/
theorem evalTerms_cast (wt : Witness) (ts : Array (UInt32 × ℕ)) :
    (evalTerms p wt.elements ts : ZMod p) = lc (wireValue p wt) ts := by
  unfold evalTerms lc
  rw [← Array.foldl_toList, foldl_evalTerms_cast]
  simp only [Nat.cast_zero, zero_add, wireValue]

/-- `evalTerms` is below `p`. -/
theorem evalTerms_lt [Fact p.Prime] (w : Array ℕ) (ts : Array (UInt32 × ℕ)) :
    evalTerms p w ts < p := by
  unfold evalTerms
  rw [← Array.foldl_toList]
  exact foldl_evalTerms_lt w _ 0 (Nat.Prime.pos Fact.out)

/-- The row check finds nothing exactly when every constraint holds as `evalTerms` computes it mod
the prime. -/
theorem firstFailingRow_eq_none_iff_evalTerms (r : R1CSv1) (w : Array ℕ) :
    firstFailingRow r w = none ↔ ∀ c ∈ r.constraints,
      evalTerms r.header.prime w c.termsA * evalTerms r.header.prime w c.termsB % r.header.prime =
        evalTerms r.header.prime w c.termsC := by
  unfold firstFailingRow
  rw [Array.findSome?_eq_none_iff]
  constructor
  · intro h c hc
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hc
    have := h (c, i) (by simp [Array.mem_zipIdx_iff_getElem?, hi])
    simpa using this
  · rintro h ⟨c, i⟩ hci
    have hc : c ∈ r.constraints := by
      simp only [Array.mem_zipIdx_iff_getElem?] at hci
      exact Array.mem_of_getElem? hci
    simp [h c hc]

/-! ### The witness -/

/-- `arrayOfFn` is `Array.ofFn`. -/
theorem _root_.Clap.Serialize.arrayOfFn_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    Serialize.arrayOfFn n f = Array.ofFn fun i : Fin n ↦ f i := by
  have key : ∀ m i (acc : Array α), n - i = m → i ≤ n → acc.size = i →
      (∀ j (hj : j < acc.size), acc[j] = f j) →
      (arrayOfFn.go n f i acc).size = n ∧
        ∀ j (hj : j < (arrayOfFn.go n f i acc).size), (arrayOfFn.go n f i acc)[j] = f j := by
    intro m
    induction m with
    | zero =>
      intro i acc hm hi hs he
      rw [arrayOfFn.go, if_neg (by omega)]
      exact ⟨by omega, he⟩
    | succ m ih =>
      intro i acc hm hi hs he
      rw [arrayOfFn.go, if_pos (by omega)]
      refine ih (i + 1) _ (by omega) (by omega) (by simp [hs]) fun j hj ↦ ?_
      rw [Array.getElem_push]
      split
      · exact he j _
      · rw [Array.size_push] at hj
        congr
        omega
  obtain ⟨hs, he⟩ := key _ 0 (.emptyWithCapacity n) rfl (Nat.zero_le _) (by simp) (by simp)
  exact Array.ext (by rw [arrayOfFn, hs, Array.size_ofFn]) fun j h1 _ ↦ by
    rw [Array.getElem_ofFn]
    exact he j h1

/-! ### The statements -/

/-- The R1CS of the rows holds under `w` exactly when ONE is 1 and every row holds. -/
theorem rowsToR1CS_sat [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) (w : ℕ → ZMod p) :
    r.Sat w ↔ w 0 = 1 ∧ ∀ q ∈ rows, q.Holds w := by
  obtain ⟨-, -, -, hcs, -⟩ := rowsToR1CS_ok h
  obtain ⟨hsize, hspec⟩ := rowsToConstraints_ok rows 0 _ r.constraints hcs rfl
    (fun j c h ↦ by simp at h) (Nat.zero_le _)
  have key : ∀ q c, quadraticToConstraint q = .ok c →
      (lc w c.termsA * lc w c.termsB = lc w c.termsC ↔ q.Holds w) := by
    intro q c hqc
    obtain ⟨ha, hb, hc⟩ := quadraticToConstraint_ok hqc
    rw [lc_eq_evalCoeffs ha, lc_eq_evalCoeffs hb, lc_eq_evalCoeffs hc]
    rfl
  unfold R1CSv1.Sat
  refine and_congr_right fun _ ↦ ⟨fun hall q hq ↦ ?_, fun hall c hc ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hq
    have hj' : j < r.constraints.size := by
      have := (Array.getElem?_eq_some_iff.mp hj).1
      omega
    obtain ⟨q', hq', hqc⟩ := hspec j r.constraints[j] (Array.getElem?_eq_getElem hj')
    rw [hj, Option.some.injEq] at hq'
    subst hq'
    exact (key _ _ hqc).mp (hall _ (Array.getElem_mem hj'))
  · obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hc
    obtain ⟨q, hq, hqc⟩ := hspec j c hj
    exact (key _ _ hqc).mpr (hall q (Array.mem_of_getElem? hq))

/-- The header of the R1CS of the rows names the prime, no outputs, the inputs and the wires, and
its label map is `label`. -/
theorem rowsToR1CS_header [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) :
    r.header.prime = p ∧ r.header.nPubOut = 0 ∧ r.header.nPubIn.toNat = nPub ∧
      r.header.nPrvIn.toNat = nPrv ∧ r.header.nWires.toNat = numWires ∧
      r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label) := by
  obtain ⟨hW, hP, hV, -, hp, h0, hw, hpub, hprv, hmap⟩ := rowsToR1CS_ok h
  refine ⟨hp, h0, ?_, ?_, ?_, hmap⟩
  · rw [hpub, UInt32.toNat_ofNat_of_lt' hP]
  · rw [hprv, UInt32.toNat_ofNat_of_lt' hV]
  · rw [hw, UInt32.toNat_ofNat_of_lt' hW]

/-- The witness copies the header and, below `numWires`, holds at wire `j` the value of ONE and
the trace at label `j`. -/
theorem toWtns_ok [Fact p.Prime] {r : R1CSv1} {numVars numWires : ℕ} {label : ℕ → ℕ}
    {T : Array (ZMod p)} {wt : Witness}
    (hmap : r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label))
    (hlabel : ∀ j < numWires, label j < UInt64.size)
    (h : Compilation.toWtns ⟨r, numVars⟩ T = .ok wt) :
    wt.prime = p ∧ wt.n8 = r.header.fieldElemSize ∧ wt.nVars = r.header.nWires ∧
      T.size = numVars ∧ ∀ j < numWires, wireValue p wt j = fullWires T (label j) := by
  unfold Compilation.toWtns at h
  dsimp only at h
  split at h
  · cases h
  rename_i hsize
  cases h
  refine ⟨rfl, rfl, rfl, by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using hsize,
    fun j hj ↦ ?_⟩
  simp only [wireValue, hmap, Serialize.arrayOfFn_eq, Array.size_ofFn]
  rw [Array.getElem?_ofFn, dif_pos hj, Option.getD_some]
  have hl : (Array.ofFn fun i : Fin numWires ↦ (UInt64.ofNat ∘ label) ↑i)[j]!.toNat = label j := by
    simp only [Function.comp_apply, Array.size_ofFn, hj, getElem!_pos, Array.getElem_ofFn,
      UInt64.toNat_ofNat_of_lt' (hlabel j hj)]
  simp only [hl, fullWires]
  split
  · exact Nat.cast_one
  · cases T[label j - 1]? with
    | none => simp only [Option.map_none, Option.getD_none, Nat.cast_zero]
    | some v => exact ZMod.natCast_zmod_val v

/-- The row check over the R1CS's prime finds nothing exactly when the witness satisfies the
R1CS. -/
theorem firstFailingRow_eq_none_iff [Fact p.Prime] {r : R1CSv1} {wt : Witness}
    (hp : r.header.prime = p) (h0 : wt.elements[0]? = some 1) :
    firstFailingRow r wt.elements = none ↔ r.Sat (wireValue p wt) := by
  rw [firstFailingRow_eq_none_iff_evalTerms, hp]
  unfold R1CSv1.Sat
  have hw0 : wireValue p wt 0 = 1 := by simp only [wireValue, h0, Option.getD_some, Nat.cast_one]
  rw [and_iff_right hw0]
  refine forall₂_congr fun c _ ↦ ?_
  rw [← evalTerms_cast, ← evalTerms_cast, ← evalTerms_cast, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (evalTerms_lt _ c.termsC)]

/-- ONE is 1 in the witness when label 0 is ONE. -/
theorem toWtns_one [Fact p.Prime] {r : R1CSv1} {numVars numWires : ℕ} {label : ℕ → ℕ}
    {T : Array (ZMod p)} {wt : Witness}
    (hmap : r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label))
    (hlabel : ∀ j < numWires, label j < UInt64.size)
    (h : Compilation.toWtns ⟨r, numVars⟩ T = .ok wt) (h0 : label 0 = 0) (hw : 0 < numWires) :
    wireValue p wt 0 = 1 := by
  rw [(toWtns_ok hmap hlabel h).2.2.2.2 0 hw, h0]
  simp [fullWires]

/-- `toWtns` succeeds on a trace with one value per slot. -/
theorem toWtns_eq_ok_of_size [Fact p.Prime] {r : R1CSv1} {numVars : ℕ} {T : Array (ZMod p)}
    (h : T.size = numVars) : ∃ wt, Compilation.toWtns ⟨r, numVars⟩ T = .ok wt := by
  unfold Compilation.toWtns
  simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

end Clap.SoundComplete
