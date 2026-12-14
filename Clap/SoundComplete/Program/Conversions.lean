import Clap.Model.Convert.Specialised

/-! What the bridge needs of the conversions. The halves of an appended layout, the product of two
conversions, and when a conversion is onto and of fixed width. -/

namespace Clap

open Lang

variable {p : ℕ}

/-! ### The halves of an appended layout -/

section Halves

variable {α₁ α₂ α₃ : Type} {C₁ : Conversion p α₁} {C₂ : Conversion p α₂} {C₃ : Conversion p α₃}
  {state : ClapMState p} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {v₁ : C₁.IdealT} {v₂ : C₂.IdealT}
  {v₃ : C₃.IdealT}

/-- The first half of a layout that is two laid end to end, when the widths of that half agree. -/
theorem converts_left_of_append (h : Converts C₃ state x₃ v₃)
    (h_ptr : C₃.toExprs x₃ = C₁.toExprs x₁ ++ C₂.toExprs x₂)
    (h_val : C₃.conversion v₃ = C₁.conversion v₁ ++ C₂.conversion v₂)
    (hw : (C₁.conversion v₁).length = (C₁.toExprs x₁).length) : Converts C₁ state x₁ v₁ := by
  obtain ⟨_, hvs, hwf, hval⟩ := h
  have hlt : ∀ i : Fin (C₁.toExprs x₁).length, (i : ℕ) < (C₃.toExprs x₃).length := fun i ↦ by
    rw [h_ptr, List.length_append]
    exact Nat.lt_add_right _ i.2
  refine ⟨hw, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := hvs ⟨i, hlt i⟩
    simp only [Fin.getElem_fin, h_ptr] at this
    rwa [List.getElem_append_left i.2] at this
  · have := hwf ⟨i, hlt i⟩
    simp only [Fin.getElem_fin, h_ptr] at this
    rwa [List.getElem_append_left i.2] at this
  · have := hval ⟨i, hlt i⟩
    simp only [Fin.getElem_fin, h_ptr, h_val] at this
    rwa [List.getElem_append_left i.2, List.getElem_append_left (hw.symm ▸ i.2)] at this

/-- The second half of a layout that is two laid end to end. -/
theorem converts_right_of_append (h : Converts C₃ state x₃ v₃)
    (h_ptr : C₃.toExprs x₃ = C₁.toExprs x₁ ++ C₂.toExprs x₂)
    (h_val : C₃.conversion v₃ = C₁.conversion v₁ ++ C₂.conversion v₂)
    (hw : (C₁.conversion v₁).length = (C₁.toExprs x₁).length) : Converts C₂ state x₂ v₂ := by
  obtain ⟨hlen, hvs, hwf, hval⟩ := h
  have hw₂ : (C₂.conversion v₂).length = (C₂.toExprs x₂).length := by
    rw [h_ptr, h_val, List.length_append, List.length_append] at hlen
    omega
  have hlt : ∀ i : Fin (C₂.toExprs x₂).length,
      (C₁.toExprs x₁).length + i < (C₃.toExprs x₃).length := fun i ↦ by
    rw [h_ptr, List.length_append]
    exact Nat.add_lt_add_left i.2 _
  refine ⟨hw₂, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := hvs ⟨_, hlt i⟩
    simp only [Fin.getElem_fin, h_ptr] at this
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
    simpa using this
  · have := hwf ⟨_, hlt i⟩
    simp only [Fin.getElem_fin, h_ptr] at this
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
    simpa using this
  · have := hval ⟨_, hlt i⟩
    simp only [Fin.getElem_fin, h_ptr, h_val] at this
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (hw ▸ Nat.le_add_right _ _)] at this
    simpa [hw] using this

end Halves

/-! ### The product of two conversions -/

/-- Two values laid one after the other. -/
abbrev Conversion.prod {α β : Type} (C₁ : Conversion p α) (C₂ : Conversion p β) :
    Conversion p (α × β) where
  IdealT := C₁.IdealT × C₂.IdealT
  toExprs x := C₁.toExprs x.1 ++ C₂.toExprs x.2
  conversion v := C₁.conversion v.1 ++ C₂.conversion v.2

namespace Conversion.prod

variable {α β : Type} {C₁ : Conversion p α} {C₂ : Conversion p β} {state : ClapMState p}
  {x : α × β} {v : C₁.IdealT × C₂.IdealT}

theorem converts_fst (h : Converts (C₁.prod C₂) state x v)
    (hw : (C₁.conversion v.1).length = (C₁.toExprs x.1).length) : Converts C₁ state x.1 v.1 :=
  converts_left_of_append h rfl rfl hw

theorem converts_snd (h : Converts (C₁.prod C₂) state x v)
    (hw : (C₁.conversion v.1).length = (C₁.toExprs x.1).length) : Converts C₂ state x.2 v.2 :=
  converts_right_of_append h rfl rfl hw

end Conversion.prod

namespace SoundComplete

/-! ### Onto and width -/

/-- Every list of `n` field elements is the encoding of some value. -/
def Onto {ι : Type} (enc : ι → List (ZMod p)) (n : ℕ) : Prop :=
  ∀ x : List (ZMod p), x.length = n → ∃ v, enc v = x

/-- Every encoding has `n` field elements. -/
def Width {ι : Type} (enc : ι → List (ZMod p)) (n : ℕ) : Prop := ∀ v, (enc v).length = n

/-! The pair conversion is onto and of width two. -/

theorem onto_FPair : Onto (FPair.conversion (p := p)).conversion 2 := fun x hx ↦ by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hx
  exact ⟨(a, b), rfl⟩

theorem width_FPair : Width (FPair.conversion (p := p)).conversion 2 := fun _ ↦ rfl

/-! Distinct numbers below `p` stay distinct in `ZMod p`, so a bit is not `2` when `2 < p`. -/

theorem natCast_ne_of_lt {a b : ℕ} (ha : a < p) (hb : b < p) (h : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := fun e ↦ by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact h e

theorem bit_ne_two (hp : 2 < p) (b : Bool) : (if b then (1 : ZMod p) else 0) ≠ 2 := by
  have h := natCast_ne_of_lt (p := p) (a := if b then 1 else 0) (b := 2) (by split <;> omega) hp
    (by split <;> omega)
  cases b <;> simpa using h

end SoundComplete

end Clap
