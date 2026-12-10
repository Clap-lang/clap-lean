import Clap.Model.Convert.Specialised

namespace Clap

variable {p : ℕ}

lemma converts_append_of_eq
  {α₁ α₂ α₃ : Type}
  {C₁ : Conversion p α₁}
  {C₂ : Conversion p α₂}
  {C₃ : Conversion p α₃}
  {state : ClapMState p}
  {x₁ : α₁} {x₂ : α₂} {x₃ : α₃}
  {v₁ : C₁.IdealT} {v₂ : C₂.IdealT} {v₃ : C₃.IdealT}
  (h₁ : Converts C₁ state x₁ v₁)
  (h₂ : Converts C₂ state x₂ v₂)
  (h₃ : C₃.toExprs x₃ = C₁.toExprs x₁ ++ C₂.toExprs x₂)
  (h₄ : C₃.conversion v₃ = C₁.conversion v₁ ++ C₂.conversion v₂)
:
  Converts C₃ state x₃ v₃
:= by
  obtain ⟨len₁, varSet₁, wf₁, val₁⟩ := h₁
  obtain ⟨len₂, varSet₂, wf₂, val₂⟩ := h₂
  constructor
  · intro ⟨i, h_i⟩
    simp only [Fin.getElem_fin, h₃, List.getElem_append]
    split
    · exact varSet₁ ⟨i, by grind⟩
    · exact varSet₂ ⟨i - (C₁.toExprs x₁).length, by grind⟩
  · intro ⟨i, h_i⟩
    simp only [Fin.getElem_fin, h₃, List.getElem_append]
    split
    · exact wf₁ ⟨i, by grind⟩
    · exact wf₂ ⟨i - (C₁.toExprs x₁).length, by grind⟩
  · intro ⟨i, h_i⟩
    simp only [Fin.getElem_fin, h₃, h₄, List.getElem_append]
    split
    · rw [dif_pos (by grind)]
      exact val₁ ⟨i, by grind⟩
    · rw [dif_neg (by grind)]
      simp only [len₁]
      exact val₂ ⟨i - (C₁.toExprs x₁).length, by grind⟩
  · grind

abbrev Conversion.vector {β : Type} (C : Conversion p β) (k : ℕ) : Conversion p (Vector β k) where
  IdealT := Vector C.IdealT k
  toExprs xs := (xs.toList.map C.toExprs).flatten
  conversion vs := (vs.toList.map C.conversion).flatten

namespace Conversion.vector

variable {β : Type} {C : Conversion p β} {state : ClapMState p}

@[simp]
lemma converts_empty : Converts (C.vector 0) state #v[] #v[] := by
  constructor <;> simp

lemma converts_push
  {k}
  {xs : Vector β k}
  {x : β}
  {vs : Vector C.IdealT k}
  {v : C.IdealT}
  (h₁ : Converts (C.vector k) state xs vs)
  (h₂ : Converts C state x v) :
  Converts (C.vector (k + 1)) state (xs.push x) (vs.push v) :=
  converts_append_of_eq h₁ h₂ (by simp [Vector.toList_push]) (by simp [Vector.toList_push])

lemma converts_of_forall
  {k}
  {xs : Vector β k}
  {vs : Vector C.IdealT k}
  (h : ∀ i : Fin k, Converts C state xs[i] vs[i]) :
  Converts (C.vector k) state xs vs := by
  induction k with
  | zero =>
    obtain rfl : xs = #v[] := by grind
    obtain rfl : vs = #v[] := by grind
    exact converts_empty
  | succ k ih =>
    have h_push := converts_push (ih (xs := xs.pop) (vs := vs.pop)
      (fun i ↦ by simpa using h i.castSucc)) (h (Fin.last k))
    convert h_push using 1 <;> (ext i hi; rw [Vector.getElem_push]; split <;> simp; grind)

end Conversion.vector

end Clap

namespace Clap.Lang.FArray

variable {p : ℕ}

lemma converts_flatten
  {k w}
  {state : ClapMState p}
  {exprs : Vector (FArray p w) k}
  {vals : Vector (Vector Bool w) k}
  (h : Converts (Conversion.vector FArray.conversion k) state exprs vals) :
  Converts FArray.conversion state exprs.flatten vals.flatten := converts_cast h
    (by simp [Vector.flatten, Vector.toList, Function.comp_def])
    (by simp [Vector.flatten, Vector.toList, Function.comp_def])

lemma converts_vector_getElem
  {k w}
  {state : ClapMState p}
  {exprs : Vector (FArray p w) k}
  {vals : Vector (Vector Bool w) k}
  {i : ℕ}
  (h₁ : Converts (Conversion.vector FArray.conversion k) state exprs vals)
  (h₂ : i < k) :
  Converts FArray.conversion state exprs[i] vals[i] := by
  have h_flat := converts_flatten h₁
  rw [converts_iff_FB_converts] at h_flat ⊢
  intro ⟨j, hj⟩
  have h_div : (i * w + j) / w = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have h_mod : (i * w + j) % w = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have := h_flat ⟨i * w + j, by nlinarith⟩
  simp only [Fin.getElem_fin, Vector.getElem_flatten, h_div, h_mod] at this
  exact this

lemma converts_vector_set
  {k w}
  {state : ClapMState p}
  {exprs : Vector (FArray p w) k}
  {vals : Vector (Vector Bool w) k}
  {x : FArray p w}
  {v : Vector Bool w}
  {i : ℕ}
  (h₁ : Converts (Conversion.vector FArray.conversion k) state exprs vals)
  (h₂ : Converts FArray.conversion state x v)
  (h₃ : i < k) :
  Converts (Conversion.vector FArray.conversion k) state (exprs.set i x) (vals.set i v) :=
  Conversion.vector.converts_of_forall fun ⟨j, hj⟩ ↦ by
  by_cases h_ji : j = i
  · subst h_ji
    simpa using h₂
  · simp only [Fin.getElem_fin, Vector.getElem_set_ne _ _ (Ne.symm h_ji)]
    exact converts_vector_getElem h₁ hj

end Clap.Lang.FArray
