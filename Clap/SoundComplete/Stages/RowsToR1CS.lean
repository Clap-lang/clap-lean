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

/-- `coefficientsToTerms` keeps each wire and value. -/
theorem coefficientsToTerms_ok (a : Coefficients p) :
    (coefficientsToTerms a).toList = a.map (fun x ↦ (UInt32.ofNat x.1, x.2.val)) :=
  rfl

/-- The terms of `a` evaluate under `w` to the value of `a`. -/
theorem lc_eq_evalCoeffs [Fact p.Prime] {n : ℕ} {a : Coefficients p} (ha : CanonicalOver n a)
    (hn : n < UInt32.size) (w : ℕ → ZMod p) : lc w (coefficientsToTerms a) = evalCoeffs w a := by
  unfold lc
  rw [coefficientsToTerms_ok, evalCoeffs_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  simp only [Function.comp_apply, ZMod.natCast_val, ZMod.cast_id', id_eq,
    UInt32.toNat_ofNat_of_lt' (lt_trans (ha.2 x hx).1 hn)]

/-- The constraint of a row holds the terms of its three sides. -/
theorem quadraticToConstraint_ok (q : NormalQuadratic p) :
    (quadraticToConstraint q).termsA = coefficientsToTerms q.A ∧
      (quadraticToConstraint q).termsB = coefficientsToTerms q.B ∧
      (quadraticToConstraint q).termsC = coefficientsToTerms q.C :=
  ⟨rfl, rfl, rfl⟩

/-- From an accumulator with the constraints of the first `i` rows, `rowsToConstraints` gives the
constraint of every row. -/
theorem rowsToConstraints_ok (rows : Array (NormalQuadratic p)) (i : ℕ) (acc : Array Constraint)
    (hacc : acc.toList = (rows.toList.take i).map quadraticToConstraint) (hi : i ≤ rows.size) :
    rowsToConstraints rows i acc = rows.map quadraticToConstraint := by
  fun_induction rowsToConstraints rows i acc
  case case1 j acc hj ih =>
    exact ih (by simp [hacc, List.take_add_one, hj]) (by omega)
  case case2 j acc hj =>
    rw [← Array.toList_inj, hacc,
      List.take_of_length_le (by simp only [Array.length_toList]; omega), Array.toList_map]

/-- When `rowsToR1CS` succeeds, the R1CS holds the rows' constraints, the header fields and the
label map. -/
theorem rowsToR1CS_ok {rows : Array (NormalQuadratic p)} {nPub nPrv numWires nLabels : ℕ}
    {label : ℕ → ℕ} {r : R1CSv1} (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) :
    rowsToConstraints rows 0 (.emptyWithCapacity rows.size) = r.constraints ∧
      r.header.prime = p ∧ r.header.nPubOut = 0 ∧ r.header.nWires = UInt32.ofNat numWires ∧
      r.header.nPubIn = UInt32.ofNat nPub ∧ r.header.nPrvIn = UInt32.ofNat nPrv ∧
      r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label) := by
  unfold rowsToR1CS at h
  obtain ⟨_, -, h⟩ := except_bind_eq_ok.mp h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r)
    (hrows : ∀ q ∈ rows, CanonicalOver numWires q.A ∧ CanonicalOver numWires q.B ∧
      CanonicalOver numWires q.C)
    (hW : numWires < UInt32.size) (w : ℕ → ZMod p) :
    r.Sat w ↔ w 0 = 1 ∧ ∀ q ∈ rows, q.Holds w := by
  obtain ⟨hcs, -⟩ := rowsToR1CS_ok h
  rw [rowsToConstraints_ok rows 0 (.emptyWithCapacity rows.size) (by simp) (Nat.zero_le _)] at hcs
  have key : ∀ q ∈ rows, (lc w (quadraticToConstraint q).termsA *
      lc w (quadraticToConstraint q).termsB = lc w (quadraticToConstraint q).termsC ↔
        q.Holds w) := by
    intro q hq
    obtain ⟨hA, hB, hC⟩ := hrows q hq
    obtain ⟨ha, hb, hc⟩ := quadraticToConstraint_ok q
    rw [ha, hb, hc, lc_eq_evalCoeffs hA hW, lc_eq_evalCoeffs hB hW, lc_eq_evalCoeffs hC hW]
    rfl
  unfold R1CSv1.Sat
  rw [← hcs]
  refine and_congr_right fun _ ↦ ⟨fun hall q hq ↦ ?_, fun hall c hc ↦ ?_⟩
  · exact (key q hq).mp (hall _ (Array.mem_map.mpr ⟨q, hq, rfl⟩))
  · obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hc
    exact (key q hq).mpr (hall q hq)

/-- The header of the R1CS of the rows names the prime, no outputs, the inputs and the wires, and
its label map is `label`. -/
theorem rowsToR1CS_header [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) (hin : nPub + nPrv < numWires)
    (hW : numWires < UInt32.size) :
    r.header.prime = p ∧ r.header.nPubOut = 0 ∧ r.header.nPubIn.toNat = nPub ∧
      r.header.nPrvIn.toNat = nPrv ∧ r.header.nWires.toNat = numWires ∧
      r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label) := by
  obtain ⟨-, hp, h0, hw, hpub, hprv, hmap⟩ := rowsToR1CS_ok h
  have hP : nPub < UInt32.size := by omega
  have hV : nPrv < UInt32.size := by omega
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
    (h : Compilation.toWtns ⟨r, numVars⟩ T = wt) :
    wt.prime = p ∧ wt.n8 = r.header.fieldElemSize ∧ wt.nVars = r.header.nWires ∧
      ∀ j < numWires, wireValue p wt j = fullWires T (label j) := by
  subst h
  refine ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩
  simp only [Compilation.toWtns, wireValue, hmap, Serialize.arrayOfFn_eq, Array.size_ofFn]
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
    (h : Compilation.toWtns ⟨r, numVars⟩ T = wt) (h0 : label 0 = 0) (hw : 0 < numWires) :
    wireValue p wt 0 = 1 := by
  rw [(toWtns_ok hmap hlabel h).2.2.2 0 hw, h0]
  simp [fullWires]

end Clap.SoundComplete
