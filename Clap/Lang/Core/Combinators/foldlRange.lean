import Clap.Model.Convert.Specialised

namespace Clap.Lang

variable {p : ℕ}

def foldlRange {α : Type} (n : ℕ) (init : α) (body : α → Fin n → ClapM p α) : ClapM p α :=
  Fin.foldlM n body init

lemma convertsM_foldlRange
  {n} {α β δ}
  {C_ctx : Conversion p δ}
  {C_acc : Conversion p α}
  (abs : β → C_acc.IdealT)
  {body : α → Fin n → ClapM p α}
  {spec : β → Fin n → β}
  {state : ClapMState p}
  {ctx : δ}
  {ctx_val : C_ctx.IdealT}
  {init : α}
  {init_val : β}
  (h₁ : Converts C_ctx state ctx ctx_val)
  (h₂ : Converts C_acc state init (abs init_val))
  (h₃ : ∀ (i : Fin n) {state' : ClapMState p} {acc acc_val},
          Converts C_ctx state' ctx ctx_val →
          Converts C_acc state' acc (abs acc_val) →
          ConvertsM C_acc (body acc i) state' (abs (spec acc_val i)) True) :
  ConvertsM C_acc (foldlRange n init body) state (abs (Fin.foldl n spec init_val)) True := by
  unfold foldlRange
  induction n generalizing state init init_val with
  | zero =>
    rw [Fin.foldlM_zero, Fin.foldl_zero]
    apply convertsM_pure
    · exact h₂
    · trivial
  | succ n ih =>
    rw [Fin.foldlM_succ_last, Fin.foldl_succ_last]
    beta_reduce
    have h_ih := ih (body := fun acc i ↦ body acc i.castSucc) (spec := fun acc i ↦ spec acc i.castSucc)
      h₁ h₂ (fun i ↦ h₃ i.castSucc)
    step h_ih as acc
    apply convertsM_of_convertsM (h₃ (Fin.last n) h₁ h_acc) rfl
    simp

end Clap.Lang
