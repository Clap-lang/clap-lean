import Clap.SoundComplete.Stages.RowsToR1CS

/-! The loops of `validate`, the last-wire loop of `validateLC`, and what `rowsToR1CS` checks. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem

variable {p : ℕ}

/-! ### Loops that yield or throw -/

/-- If every successful step yields and shows `P`, a successful loop shows `P` for every element. -/
theorem forIn_inv {α β ε : Type} {f : α → β → Except ε (ForInStep β)} {P : α → Prop}
    (hP : ∀ x b s, f x b = .ok s → P x ∧ ∃ b', s = .yield b') :
    ∀ {l : List α} {b r : β}, forIn l b f = .ok r → ∀ x ∈ l, P x
  | [], _, _, _ => by simp
  | x :: xs, b, r, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := except_bind_eq_ok.mp h
    obtain ⟨hx, b', rfl⟩ := hP x b s hs
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact forIn_inv hP h y hy

/-- If every successful step of a unit `forIn'` yields and shows `P`, a successful loop shows `P`
for every element. -/
theorem forIn'_inv {α ε : Type} {P : α → Prop} :
    ∀ {l : List α} {f : (a : α) → a ∈ l → PUnit.{1} → Except ε (ForInStep PUnit)} {r : PUnit},
    (∀ x hx s, f x hx PUnit.unit = .ok s → P x ∧ s = .yield PUnit.unit) →
    forIn' l PUnit.unit f = .ok r → ∀ x ∈ l, P x
  | [], _, _, _, _ => by simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | x :: xs, f, r, hP, h => by
    rw [List.forIn'_cons] at h
    obtain ⟨s, hs, h⟩ := except_bind_eq_ok.mp h
    obtain ⟨hx, rfl⟩ := hP x _ s hs
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact forIn'_inv (fun a ha s hs ↦ hP a _ s hs) h y hy

/-- A unit loop over a list succeeds when every step yields. -/
theorem forIn_unit_ok {α ε : Type} {f : α → PUnit → Except ε (ForInStep PUnit)} :
    ∀ {l : List α}, (∀ x ∈ l, f x PUnit.unit = .ok (.yield PUnit.unit)) →
    forIn l PUnit.unit f = .ok PUnit.unit
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact forIn_unit_ok fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- A unit loop over an array succeeds when every step yields. -/
theorem forIn_array_unit_ok {α ε : Type} {xs : Array α} {f : α → PUnit → Except ε (ForInStep PUnit)}
    (h : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  rw [← Array.forIn_toList]
  exact forIn_unit_ok fun x hx ↦ h x (Array.mem_toList_iff.mp hx)

/-- A unit `forIn'` over a list succeeds when every step yields. -/
theorem forIn'_unit_ok {α ε : Type} :
    ∀ {l : List α} {f : (a : α) → a ∈ l → PUnit → Except ε (ForInStep PUnit)},
    (∀ x (hx : x ∈ l), f x hx PUnit.unit = .ok (.yield PUnit.unit)) →
    forIn' l PUnit.unit f = .ok PUnit.unit
  | [], _, _ => rfl
  | x :: xs, f, h => by
    rw [List.forIn'_cons, h x List.mem_cons_self]
    exact forIn'_unit_ok fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- A unit `forIn'` over a range succeeds when every step yields. -/
theorem forIn'_range_unit_ok {ε : Type} {m : ℕ}
    {f : (i : ℕ) → i ∈ [:m] → PUnit → Except ε (ForInStep PUnit)}
    (h : ∀ i (hi : i ∈ [:m]), f i hi PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn' [:m] PUnit.unit f = .ok PUnit.unit := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact forIn'_unit_ok fun x hx ↦ h x _

/-! ### `validateLC` -/

/-- A loop that tracks the last wire succeeds on increasing wires when each step accepts a wire
above the last. -/
theorem forIn_last_ok {ε : Type} {f : UInt32 × ℕ → Option ℕ → Except ε (ForInStep (Option ℕ))} :
    ∀ {l : List (UInt32 × ℕ)},
    (∀ x ∈ l, ∀ last : Option ℕ, (∀ v ∈ last, v < x.1.toNat) →
      f x last = .ok (.yield (some x.1.toNat))) →
    l.Pairwise (fun a b ↦ a.1.toNat < b.1.toNat) →
    ∀ last : Option ℕ, (∀ v ∈ last, ∀ x ∈ l, v < x.1.toNat) → ∃ r, forIn l last f = .ok r
  | [], _, _, last, _ => ⟨last, rfl⟩
  | x :: xs, hf, hs, last, hlast => by
    rw [List.forIn_cons, hf x List.mem_cons_self last (fun v hv ↦ hlast v hv x List.mem_cons_self)]
    exact forIn_last_ok (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) hs.of_cons (some x.1.toNat)
      (fun v hv y hy ↦ by cases hv; exact List.rel_of_pairwise_cons hs hy)

/-- A loop that tracks the last wire, run from none on increasing accepted wires, returns unit. -/
theorem forIn_last_unit_ok {ε : Type} {l : List (UInt32 × ℕ)}
    {f : UInt32 × ℕ → Option ℕ → Except ε (ForInStep (Option ℕ))}
    (hf : ∀ x ∈ l, ∀ last : Option ℕ, (∀ v ∈ last, v < x.1.toNat) →
      f x last = .ok (.yield (some x.1.toNat)))
    (hs : l.Pairwise (fun a b ↦ a.1.toNat < b.1.toNat)) :
    (do let _ ← forIn l (none : Option ℕ) f; pure ()) = (.ok () : Except ε Unit) := by
  obtain ⟨r, hr⟩ := forIn_last_ok hf hs none (by simp)
  rw [hr]
  rfl

/-- `validateLC` passes on increasing wires below `nWires` with coefficients in `(0, prime)`. -/
theorem validateLC_ok {nWires prime row : ℕ} {name : String} {terms : Array (UInt32 × ℕ)}
    (hs : terms.toList.Pairwise (fun a b ↦ a.1.toNat < b.1.toNat))
    (hb : ∀ x ∈ terms.toList, x.1.toNat < nWires ∧ 0 < x.2 ∧ x.2 < prime) :
    R1CSv1.validateLC nWires prime row name terms = .ok () := by
  unfold R1CSv1.validateLC
  dsimp only
  rw [← Array.forIn_toList]
  apply forIn_last_unit_ok _ hs
  intro x hx last hlast
  obtain ⟨h₁, h₂, h₃⟩ := hb x hx
  cases last with
  | none => simp [h₁, h₂, h₃]; rfl
  | some l => simp [h₁, h₂, h₃, hlast l rfl]; rfl

/-- When each successful step shows `P` and moves the last wire up, a successful loop shows `P` and
increasing wires above the start. -/
theorem forIn_last_inv {ε : Type} {f : UInt32 × ℕ → Option ℕ → Except ε (ForInStep (Option ℕ))}
    {P : UInt32 × ℕ → Prop}
    (hf : ∀ x last s, f x last = .ok s →
      P x ∧ (∀ v ∈ last, v < x.1.toNat) ∧ s = .yield (some x.1.toNat)) :
    ∀ {l : List (UInt32 × ℕ)} {last r}, forIn l last f = .ok r →
      (∀ x ∈ l, P x) ∧ l.Pairwise (fun a b ↦ a.1.toNat < b.1.toNat) ∧
        ∀ v ∈ last, ∀ x ∈ l, v < x.1.toNat
  | [], _, _, _ => by
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      Option.mem_def, and_self]
  | x :: xs, last, r, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := except_bind_eq_ok.mp h
    obtain ⟨hx, hlast, rfl⟩ := hf x last s hs
    obtain ⟨ih₁, ih₂, ih₃⟩ := forIn_last_inv hf h
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun y hy ↦ ih₃ _ rfl y hy, ih₂⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ih₁ y hy
    · intro v hv y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlast v hv
      · exact lt_trans (hlast v hv) (ih₃ _ rfl y hy)

/-! ### What `rowsToR1CS` checks -/

/-- When `rowsToR1CS` succeeds, the header holds the field size, the row count and `nLabels`, and
the constraints fit a 64-bit size. -/
theorem rowsToR1CS_sizes {rows : Array (NormalQuadratic p)} {nPub nPrv numWires nLabels : ℕ}
    {label : ℕ → ℕ} {r : R1CSv1} (h : rowsToR1CS rows nPub nPrv numWires label nLabels = .ok r) :
    r.header.fieldElemSize = UInt32.ofNat (fieldSizeFor p) ∧
      r.header.mConstraints = UInt32.ofNat rows.size ∧
      r.header.nLabels = UInt64.ofNat nLabels ∧ r.constraintsByteSize < UInt64.size := by
  unfold rowsToR1CS at h
  obtain ⟨_, hb, h⟩ := except_bind_eq_ok.mp h
  cases h
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold checked64 at hb
  split at hb
  · rename_i hlt
    exact hlt
  · cases hb

/-- The constraint of a row counts the terms of its three sides. -/
theorem quadraticToConstraint_counts [Fact p.Prime] {n : ℕ} (q : NormalQuadratic p)
    (hq : CanonicalOver n q.A ∧ CanonicalOver n q.B ∧ CanonicalOver n q.C)
    (hn : n < UInt32.size) :
    (quadraticToConstraint q).nA.toNat = (quadraticToConstraint q).termsA.size ∧
      (quadraticToConstraint q).nB.toNat = (quadraticToConstraint q).termsB.size ∧
      (quadraticToConstraint q).nC.toNat = (quadraticToConstraint q).termsC.size := by
  have hlen : ∀ a : Coefficients p, CanonicalOver n a →
      (coefficientsToTerms a).size < UInt32.size := fun a ha ↦ by
    show (coefficientsToTerms a).toList.length < UInt32.size
    rw [coefficientsToTerms_ok, List.length_map]
    exact lt_of_le_of_lt (length_le_of_sorted ha.1 fun t ht ↦ (ha.2 t ht).1) hn
  obtain ⟨hA, hB, hC⟩ := hq
  exact ⟨UInt32.toNat_ofNat_of_lt' (hlen _ hA), UInt32.toNat_ofNat_of_lt' (hlen _ hB),
    UInt32.toNat_ofNat_of_lt' (hlen _ hC)⟩

end Clap.SoundComplete
