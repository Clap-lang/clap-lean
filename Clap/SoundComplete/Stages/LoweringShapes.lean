import Clap.SoundComplete.Stages.FrontEnd

/-! Each operation on forms keeps sorted wire ids up to `numVars` and no zero coefficient. -/

namespace Clap.SoundComplete

open ConstraintSystem

variable {p : Nat}

/-! ### Shapes of linear forms -/

/-- Wire ids strictly increasing and below `n`, and no zero coefficient. -/
def CanonicalOver [Fact p.Prime] (n : ℕ) (a : Coefficients p) : Prop :=
  SortedCoeffs a ∧ ∀ t ∈ a, t.1 < n ∧ t.2 ≠ 0

variable [Fact (Nat.Prime p)]

/-- The empty list is shaped. -/
theorem shaped_nil (m : Nat) : CanonicalOver (p := p) (m + 1) [] := ⟨List.Pairwise.nil, by simp⟩

/-- Inserting at a wire up to `m` keeps a list shaped. -/
theorem shaped_insertCoeff {m i : Nat} {v : ZMod p} {a : Coefficients p} (hi : i < m + 1)
    (ha : CanonicalOver (m + 1) a) : CanonicalOver (m + 1) (insertCoeff i v a) :=
  ⟨sortedCoeffs_insertCoeff i v ha.1, fun x hx ↦
    (mem_insertCoeff hx).elim (ha.2 x) fun ⟨h₁, h₂⟩ ↦ ⟨h₁ ▸ hi, h₂⟩⟩

/-- Adding a shaped list into a shaped list keeps it shaped. -/
theorem shaped_addCoeffsInto {m : Nat} {a b : Coefficients p} (ha : CanonicalOver (m + 1) a)
    (hb : CanonicalOver (m + 1) b) : CanonicalOver (m + 1) (addCoeffsInto a b) := by
  unfold addCoeffsInto
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (shaped_insertCoeff (hb.2 x List.mem_cons_self).1 ha)
      ⟨hb.1.of_cons, fun y hy ↦ hb.2 y (List.mem_cons_of_mem _ hy)⟩

/-- Scaling keeps a list shaped. -/
theorem shaped_scaleCoeffs {m : Nat} (k : ZMod p) {a : Coefficients p}
    (ha : CanonicalOver (m + 1) a) : CanonicalOver (m + 1) (scaleCoeffs k a) := by
  refine ⟨sortedCoeffs_scaleCoeffs k ha.1, fun x hx ↦ ?_⟩
  unfold scaleCoeffs at hx
  rw [List.mem_filter, List.mem_map] at hx
  obtain ⟨⟨y, hy, rfl⟩, hne⟩ := hx
  exact ⟨(ha.2 y hy).1, by simpa using hne⟩

/-- A constant is shaped. -/
theorem shaped_constantCoeffs (m : Nat) (k : ZMod p) :
    CanonicalOver (m + 1) (constantCoeffs k) :=
  shaped_insertCoeff m.succ_pos (shaped_nil m)

/-- A variable below `m` is shaped. -/
theorem shaped_variableCoeffs {m i : Nat} (hi : i < m) :
    CanonicalOver (p := p) (m + 1) (variableCoeffs i) :=
  ⟨sortedCoeffs_variableCoeffs i, by simp [variableCoeffs]; omega⟩

namespace ScaledCoeffs

open ConstraintSystem.ScaledCoeffs

/-- The terms of a scaled form are shaped. -/
def _root_.Clap.ConstraintSystem.ScaledCoeffs.Shaped (m : Nat) (s : ScaledCoeffs p) : Prop :=
  CanonicalOver (m + 1) s.terms

/-- The list of a shaped scaled form is shaped. -/
theorem shaped_toCoeffs {m : Nat} {s : ScaledCoeffs p} (hs : s.Shaped m) :
    CanonicalOver (m + 1) s.toCoeffs := by
  rcases s with ⟨_ | ⟨k, kinv⟩, terms⟩
  · exact hs
  · exact shaped_scaleCoeffs k hs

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

/-- The three sides of a row are shaped. -/
def _root_.Clap.ConstraintSystem.NormalQuadratic.Shaped (m : Nat) (r : NormalQuadratic p) : Prop :=
  CanonicalOver (m + 1) r.A ∧ CanonicalOver (m + 1) r.B ∧ CanonicalOver (m + 1) r.C

end Clap.SoundComplete
