import Clap.SoundComplete.Stages.Lowering

/-! S7, the R1CS and its witness. The constraints are the rows, and the witness holds the trace at
each wire's label. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

variable {p : ℕ}

/-- The value of wire `i` in the witness, 0 past its elements. -/
def wireValue (p : ℕ) (wt : Witness) (i : ℕ) : ZMod p := ((wt.elements[i]?.getD 0 : ℕ) : ZMod p)

/-- The R1CS of the rows holds under `w` exactly when ONE is 1 and every row holds. -/
theorem rowsToR1CS_sat [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) (w : ℕ → ZMod p) :
    r.Sat w ↔ w 0 = 1 ∧ ∀ q ∈ rows, q.Holds w := by
  sorry

/-- The header of the R1CS of the rows names the prime, no outputs, the inputs and the wires, and
its label map is `label`. -/
theorem rowsToR1CS_header [Fact p.Prime] {rows : Array (NormalQuadratic p)}
    {nPub nPrv numWires nLabels : ℕ} {label : ℕ → ℕ} {r : R1CSv1}
    (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) :
    r.header.prime = p ∧ r.header.nPubOut = 0 ∧ r.header.nPubIn.toNat = nPub ∧
      r.header.nPrvIn.toNat = nPrv ∧ r.header.nWires.toNat = numWires ∧
      r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label) := by
  sorry

/-- The witness copies the header and, below `numWires`, holds at wire `j` the value of ONE and
the trace at label `j`. -/
theorem toWtns_ok [Fact p.Prime] {r : R1CSv1} {numVars numWires : ℕ} {label : ℕ → ℕ}
    {T : Array (ZMod p)} {wt : Witness}
    (hmap : r.wireToLabelMap = Serialize.arrayOfFn numWires (UInt64.ofNat ∘ label))
    (hlabel : ∀ j < numWires, label j < UInt64.size)
    (h : Compilation.toWtns ⟨r, numVars⟩ T = .ok wt) :
    wt.prime = p ∧ wt.n8 = r.header.fieldElemSize ∧ wt.nVars = r.header.nWires ∧
      T.size = numVars ∧ ∀ j < numWires, wireValue p wt j = fullWires T (label j) := by
  sorry

/-- The row check over the R1CS's prime finds nothing exactly when the witness satisfies the
R1CS. -/
theorem firstFailingRow_eq_none_iff [Fact p.Prime] {r : R1CSv1} {wt : Witness}
    (hp : r.header.prime = p) (h0 : wt.elements[0]? = some 1) :
    firstFailingRow r wt.elements = none ↔ r.Sat (wireValue p wt) := by
  sorry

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
