import Clap.SoundComplete.Program.Layout

/-! What the bridge needs of the conversions. The halves of an appended layout, the product of two
conversions, and which conversions are onto and of fixed width. -/

namespace Clap

open Lang SoundComplete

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

theorem converts_intro (h₁ : Converts C₁ state x.1 v.1) (h₂ : Converts C₂ state x.2 v.2) :
    Converts (C₁.prod C₂) state x v :=
  converts_append_of_eq h₁ h₂ rfl rfl

theorem converts_fst (h : Converts (C₁.prod C₂) state x v)
    (hw : (C₁.conversion v.1).length = (C₁.toExprs x.1).length) : Converts C₁ state x.1 v.1 :=
  converts_left_of_append h rfl rfl hw

theorem converts_snd (h : Converts (C₁.prod C₂) state x v)
    (hw : (C₁.conversion v.1).length = (C₁.toExprs x.1).length) : Converts C₂ state x.2 v.2 :=
  converts_right_of_append h rfl rfl hw

end Conversion.prod

namespace SoundComplete

/-- The layout of a pair of allocators under the product conversion. -/
theorem AllocLays.prod {α β : Type} {C₁ : Conversion p α} {C₂ : Conversion p β}
    {m₁ m₂ : ℕ} {a₁ : ℕ → HashConsM p (α × ℕ)} {a₂ : ℕ → HashConsM p (β × ℕ)}
    (h₁ : AllocLays C₁ m₁ a₁) (h₂ : AllocLays C₂ m₂ a₂) :
    AllocLays (C₁.prod C₂) (m₁ + m₂) fun k ↦ do
      let r₁ ← a₁ k
      let r₂ ← a₂ r₁.2
      return ((r₁.1, r₂.1), r₂.2) :=
  h₁.seq h₂ (g := Prod.mk) fun _ _ ↦ rfl

/-! ### Onto and width -/

/-- Every list of `n` field elements is the encoding of some value. -/
def Onto {ι : Type} (enc : ι → List (ZMod p)) (n : ℕ) : Prop :=
  ∀ x : List (ZMod p), x.length = n → ∃ v, enc v = x

/-- Every encoding has `n` field elements. -/
def Width {ι : Type} (enc : ι → List (ZMod p)) (n : ℕ) : Prop := ∀ v, (enc v).length = n

theorem Onto.append {ι₁ ι₂ : Type} {e₁ : ι₁ → List (ZMod p)} {e₂ : ι₂ → List (ZMod p)}
    {n₁ n₂ : ℕ} (h₁ : Onto e₁ n₁) (h₂ : Onto e₂ n₂) :
    Onto (fun v : ι₁ × ι₂ ↦ e₁ v.1 ++ e₂ v.2) (n₁ + n₂) := fun x hx ↦ by
  obtain ⟨v₁, hv₁⟩ := h₁ (x.take n₁) (by simp [hx])
  obtain ⟨v₂, hv₂⟩ := h₂ (x.drop n₁) (by simp [hx])
  exact ⟨(v₁, v₂), by simp [hv₁, hv₂]⟩

theorem Width.append {ι₁ ι₂ : Type} {e₁ : ι₁ → List (ZMod p)} {e₂ : ι₂ → List (ZMod p)}
    {n₁ n₂ : ℕ} (h₁ : Width e₁ n₁) (h₂ : Width e₂ n₂) :
    Width (fun v : ι₁ × ι₂ ↦ e₁ v.1 ++ e₂ v.2) (n₁ + n₂) := fun v ↦ by
  simp [h₁ v.1, h₂ v.2]

/-- Encodings laid one after another reach every list of `k * n` elements. -/
theorem Onto.flatten {ι : Type} {e : ι → List (ZMod p)} {n : ℕ} (h : Onto e n) :
    ∀ (k : ℕ) (x : List (ZMod p)), x.length = k * n →
      ∃ vs : List ι, vs.length = k ∧ (vs.map e).flatten = x
  | 0, x, hx => ⟨[], rfl, by simpa using (List.length_eq_zero_iff.mp (by simpa using hx)).symm⟩
  | k + 1, x, hx => by
    obtain ⟨v, hv⟩ := h (x.take n) (by simp [hx, Nat.succ_mul])
    obtain ⟨vs, hvs, hvs'⟩ := Onto.flatten h k (x.drop n) (by simp [hx, Nat.succ_mul])
    exact ⟨v :: vs, by simp [hvs], by simp [hv, hvs']⟩

theorem Onto.vector {β : Type} {C : Conversion p β} {n : ℕ} (h : Onto C.conversion n) (k : ℕ) :
    Onto (C.vector k).conversion (k * n) := fun x hx ↦ by
  obtain ⟨vs, hvs, hvs'⟩ := Onto.flatten h k x hx
  exact ⟨⟨vs.toArray, by simpa using hvs⟩, hvs'⟩

theorem Width.vector {β : Type} {C : Conversion p β} {n : ℕ} (h : Width C.conversion n) (k : ℕ) :
    Width (C.vector k).conversion (k * n) := fun vs ↦ by
  have : ∀ l : List C.IdealT, ((l.map C.conversion).flatten).length = l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, h a, Nat.succ_mul, Nat.add_comm]
  simpa using this vs.toList

/-! The conversions that are onto. -/

theorem onto_F : Onto (F.conversion (p := p)).conversion 1 := fun x hx ↦ by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
  exact ⟨a, rfl⟩

theorem onto_FUnit : Onto (FUnit.conversion (p := p)).conversion 0 := fun _ hx ↦
  ⟨(), (List.length_eq_zero_iff.mp hx).symm⟩

theorem onto_FVec (k : ℕ) : Onto (FVec.conversion (p := p) (k := k)).conversion k := fun x hx ↦
  ⟨⟨x.toArray, hx⟩, rfl⟩

theorem onto_FPair : Onto (FPair.conversion (p := p)).conversion 2 := fun x hx ↦ by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hx
  exact ⟨(a, b), rfl⟩

/-! The fixed widths. `FList` has none. -/

theorem width_F : Width (F.conversion (p := p)).conversion 1 := fun _ ↦ rfl

theorem width_FB : Width (FB.conversion (p := p)).conversion 1 := fun _ ↦ rfl

theorem width_F8 : Width (F8.conversion (p := p)).conversion 1 := fun _ ↦ rfl

theorem width_FUnit : Width (FUnit.conversion (p := p)).conversion 0 := fun _ ↦ rfl

theorem width_FPair : Width (FPair.conversion (p := p)).conversion 2 := fun _ ↦ rfl

theorem width_FVec (k : ℕ) : Width (FVec.conversion (p := p) (k := k)).conversion k := fun _ ↦ by
  simp

theorem width_FArray (k : ℕ) : Width (FArray.conversion (p := p) (k := k)).conversion k :=
  fun _ ↦ by simp

theorem width_FString (w : ℕ) : Width (FString.conversion (p := p) (w := w)).conversion (w + 1) :=
  fun _ ↦ by simp

theorem not_width_FList (n : ℕ) : ¬ Width (FList.conversion (p := p)).conversion n := fun h ↦ by
  have h₀ := h []
  have h₁ := h [true]
  simp at h₀ h₁
  omega

/-! The conversions that are not onto. Each misses a list that starts with `2`, or with `256` for
the bytes. -/

theorem natCast_ne_of_lt {a b : ℕ} (ha : a < p) (hb : b < p) (h : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := fun e ↦ by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact h e

theorem bit_ne_two (hp : 2 < p) (b : Bool) : (if b then (1 : ZMod p) else 0) ≠ 2 := by
  have h := natCast_ne_of_lt (p := p) (a := if b then 1 else 0) (b := 2) (by split <;> omega) hp
    (by split <;> omega)
  cases b <;> simpa using h

theorem not_onto_FB (hp : 2 < p) : ¬ Onto (FB.conversion (p := p)).conversion 1 := fun h ↦ by
  obtain ⟨b, hb⟩ := h [2] rfl
  exact bit_ne_two hp b (List.singleton_inj.mp hb)

theorem not_onto_F8 (hp : 256 < p) : ¬ Onto (F8.conversion (p := p)).conversion 1 := fun h ↦ by
  obtain ⟨u, hu⟩ := h [(256 : ℕ)] rfl
  exact natCast_ne_of_lt (lt_trans u.toNat_lt hp) hp (Nat.ne_of_lt u.toNat_lt)
    (List.singleton_inj.mp hu)

theorem not_onto_FArray (hp : 2 < p) (k : ℕ) :
    ¬ Onto (FArray.conversion (p := p) (k := k + 1)).conversion (k + 1) := fun h ↦ by
  obtain ⟨v, hv⟩ := h (2 :: List.replicate k 0) (by simp)
  have := congrArg (·[0]?) hv
  simp at this
  exact bit_ne_two hp _ this

theorem not_onto_FList (hp : 2 < p) : ¬ Onto (FList.conversion (p := p)).conversion 1 :=
  fun h ↦ by
  obtain ⟨l, hl⟩ := h [2] rfl
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hl)
  exact bit_ne_two hp b (List.singleton_inj.mp hl)

theorem not_onto_FString (hp : 256 < p) (w : ℕ) :
    ¬ Onto (FString.conversion (p := p) (w := w + 1)).conversion (w + 1 + 1) := fun h ↦ by
  obtain ⟨s, hs⟩ := h ((256 : ℕ) :: List.replicate (w + 1) 0) (by simp)
  have := congrArg (·[0]?) hs
  simp at this
  have hlt := FString.encodeV_val_lt (p := p) (w := w + 1) (s := s) (i := 0) (by omega)
  have h256 : (256 : ZMod p).val = 256 := by simpa using ZMod.val_natCast_of_lt hp
  rw [this, h256] at hlt
  omega

end SoundComplete

end Clap
