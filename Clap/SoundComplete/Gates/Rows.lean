import Clap.SoundComplete.MonotonicSpec

/-! Facts about gate rows that every gate proof uses. -/

namespace Clap.SoundComplete

open HashConsM ConstraintSystem

variable {p : ℕ}

/-! ### Variables of rows -/

/-- The variables the rows of `g` at slot `s` may read, which are its block's slots and its
operands' variables. -/
def GateVars (σ : HashConsSt p) (s : ℕ) (g : Gate) : Set ℕ :=
  {x | (s ≤ x ∧ x < s + gateSlots g) ∨ ∃ a ∈ WitnessGenerator.gateArgs g, x ∈ ⦃a, σ⦄.varSet}

/-- An operand in range reads only variables of its gate. -/
theorem varsIn_operand {σ : HashConsSt p} {s : ℕ} {g : Gate} {e : ExprRef}
    (he : e ∈ WitnessGenerator.gateArgs g) (hlt : e < σ.size) : VarsIn σ e (GateVars σ s g) :=
  ⟨hlt, fun _ hx ↦ .inr ⟨e, he, hx⟩⟩

/-- A slot of the block is a variable of its gate. -/
theorem slot_mem_gateVars {σ : HashConsSt p} {s x : ℕ} {g : Gate} (h₁ : s ≤ x)
    (h₂ : x < s + gateSlots g) : x ∈ GateVars σ s g :=
  .inl ⟨h₁, h₂⟩

/-- Rows that read only variables of their gate satisfy the refs and locality clauses of
`_valid`. -/
theorem valid_of_varsIn {σ σ' : HashConsSt p} {s : ℕ} {g : Gate} {rows : Array ExprRef}
    (h : ∀ c ∈ rows, VarsIn σ' c (GateVars σ s g)) :
    (∀ c ∈ rows, c < σ'.size) ∧ ∀ c ∈ rows, ∀ x ∈ ⦃c, σ'⦄.varSet,
      (s ≤ x ∧ x < s + gateSlots g) ∨ ∃ a ∈ WitnessGenerator.gateArgs g, x ∈ ⦃a, σ⦄.varSet :=
  ⟨fun c hc ↦ (h c hc).1, fun c hc _ hx ↦ (h c hc).2 hx⟩

/-! ### Values of rows -/

/-- `x + y`, `x - y` and `x * y` on values that may be missing (an unassigned variable). -/
abbrev oadd (x y : Option (ZMod p)) : Option (ZMod p) := (· + ·) <$> x <*> y
abbrev osub (x y : Option (ZMod p)) : Option (ZMod p) := (· - ·) <$> x <*> y
abbrev omul (x y : Option (ZMod p)) : Option (ZMod p) := (· * ·) <$> x <*> y

@[simp] theorem osub_some (a b : ZMod p) : osub (some a) (some b) = some (a - b) := rfl
@[simp] theorem osub_none_left (y : Option (ZMod p)) : osub none y = none := rfl
@[simp] theorem osub_none_right (x : Option (ZMod p)) : osub x none = none := by cases x <;> rfl
@[simp] theorem oadd_some (a b : ZMod p) : oadd (some a) (some b) = some (a + b) := rfl
@[simp] theorem oadd_none_left (y : Option (ZMod p)) : oadd none y = none := rfl
@[simp] theorem oadd_none_right (x : Option (ZMod p)) : oadd x none = none := by cases x <;> rfl
@[simp] theorem omul_some (a b : ZMod p) : omul (some a) (some b) = some (a * b) := rfl
@[simp] theorem omul_none_left (y : Option (ZMod p)) : omul none y = none := rfl
@[simp] theorem omul_none_right (x : Option (ZMod p)) : omul x none = none := by cases x <;> rfl

theorem osub_eq_zero {x y : Option (ZMod p)} :
    osub x y = some 0 ↔ ∃ a, x = some a ∧ y = some a := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [sub_eq_zero]
  exact eq_comm

section Rows

variable {Γ : VarStore p}

/-- Rows with known values all evaluate to zero exactly when every value is zero. -/
theorem forall₂_zero_iff {σ : HashConsSt p} :
    ∀ {rs : List ExprRef} {vs : List (Option (ZMod p))}, List.Forall₂ (HasVal Γ σ) rs vs →
      ((∀ r ∈ rs, [Γ, σ|r] = some 0) ↔ ∀ v ∈ vs, v = some 0)
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons h t => by
    simp only [List.forall_mem_cons, h.2, forall₂_zero_iff t]

/-- Two `Forall₂` facts that meet at a middle list give one between the outer lists. -/
theorem forall₂_comp {α β γ : Type} {R : γ → α → Prop} {S : α → β → Prop} {T : γ → β → Prop}
    (hRST : ∀ r a b, R r a → S a b → T r b) :
    ∀ {rs : List γ} {as : List α} {bs : List β},
      List.Forall₂ R rs as → List.Forall₂ S as bs → List.Forall₂ T rs bs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ =>
    .cons (hRST _ _ _ h₁ h₂) (forall₂_comp hRST t₁ t₂)

/-- Each element of the left list of a `Forall₂` is related to some element. -/
theorem forall₂_left_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ x ∈ l, ∃ y, R x y
  | _ :: _, _ :: _, .cons h t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h⟩
    · exact forall₂_left_mem t x hx

end Rows

end Clap.SoundComplete
