import Clap.SoundComplete.Program.Models

/-! Plain programs. A `ClapM p Unit` that reads its inputs with `liftM (mkVar i)` compiles as the
allocated program with the same run. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem HashConsM

variable {p : ℕ}

/-! ### `compile` reads only the run of the program -/

/-- Two programs with the same run compile to the same R1CS, whatever their traced copies. -/
theorem compile_congr [Fact p.Prime] {prog prog' : ClapM p Unit} [HasTrace prog] [HasTrace prog']
    {nPub nPrv : ℕ} {passes : Opt.Passes} {r : R1CSv1}
    (h : runProgram prog (nPub + nPrv) = runProgram prog' (nPub + nPrv)) :
    compile prog nPub nPrv passes = .ok r ↔ compile prog' nPub nPrv passes = .ok r := by
  have e : ∀ (q : ClapM p Unit) [HasTrace q], compile q nPub nPrv passes = .ok r ↔ _ :=
    fun q _ ↦ compile_eq_ok_iff (prog := q) (circuit := (runProgram q (nPub + nPrv)).1)
      (σ := (runProgram q (nPub + nPrv)).2.1) (cs := (runProgram q (nPub + nPrv)).2.2) rfl
  rw [e prog, e prog', h]

/-- Two programs with the same run give the same R1CS and witness, whatever their traced
copies. -/
theorem compileWithWitness_congr [Fact p.Prime] {prog prog' : ClapM p Unit} [HasTrace prog]
    [HasTrace prog'] {pub prv : Array (ZMod p)} {passes : Opt.Passes} {r : R1CSv1} {wt : Witness}
    (h : runProgram prog (pub ++ prv).size = runProgram prog' (pub ++ prv).size) :
    compileWithWitness prog pub prv passes = .ok (r, wt) ↔
      compileWithWitness prog' pub prv passes = .ok (r, wt) := by
  have e : ∀ (q : ClapM p Unit) [HasTrace q],
      compileWithWitness q pub prv passes = .ok (r, wt) ↔ _ :=
    fun q _ ↦ compileWithWitness_eq_ok_iff (prog := q)
      (circuit := (runProgram q (pub ++ prv).size).1) (σ := (runProgram q (pub ++ prv).size).2.1)
      (cs := (runProgram q (pub ++ prv).size).2.2) rfl
  rw [e prog, e prog', h]

/-- A successful `compile` does not depend on the `HasTrace` instance. -/
theorem compile_inst_irrel [Fact p.Prime] {prog : ClapM p Unit} (i₁ i₂ : HasTrace prog)
    {nPub nPrv : ℕ} {passes : Opt.Passes} {r : R1CSv1} :
    @compile p _ prog i₁ nPub nPrv passes = .ok r ↔ @compile p _ prog i₂ nPub nPrv passes = .ok r :=
  @compile_congr p _ prog prog i₁ i₂ nPub nPrv passes r rfl

/-! ### A plain program is `ap.toClapM` -/

/-- Programs with the same runs are equal. -/
theorem clapM_ext {α : Type} {a b : ClapM p α} (h : ∀ n σ, a.run n σ = b.run n σ) : a = b :=
  funext fun n ↦ funext fun σ ↦ h n σ

/-- The run of a lifted heap action followed by a program. -/
theorem run_liftM_bind {α β : Type} (x : HashConsM p α) (f : α → ClapM p β) (n : ℕ)
    (σ : HashConsSt p) :
    (liftM x >>= f).run n σ = (f (x.run σ).1).run n (x.run σ).2 := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · exact (ClapM.getResult_bind (action := liftM x) (function := f)).trans (by
      rw [ClapM.getResult_liftM, ClapM.getNumAlloc_liftM, ClapM.getHashConsState_liftM]; rfl)
  · exact (ClapM.getCircuit_bind (action := liftM x) (function := f)).trans (by
      rw [ClapM.getCircuit_liftM, ClapM.getResult_liftM, ClapM.getNumAlloc_liftM,
        ClapM.getHashConsState_liftM, Array.empty_append]; rfl)
  · exact (ClapM.getNumAlloc_bind (action := liftM x) (function := f)).trans (by
      rw [ClapM.getResult_liftM, ClapM.getNumAlloc_liftM, ClapM.getHashConsState_liftM]; rfl)
  · exact (ClapM.getHashConsState_bind (action := liftM x) (function := f)).trans (by
      rw [ClapM.getResult_liftM, ClapM.getNumAlloc_liftM, ClapM.getHashConsState_liftM]; rfl)

/-- Reading two inputs one `liftM` at a time is one lifted allocator. -/
theorem liftM_bind_liftM {α β γ : Type} (x : HashConsM p α) (g : α → HashConsM p β)
    (f : α → β → ClapM p γ) :
    (liftM x >>= fun a ↦ liftM (g a) >>= f a) =
      (liftM (x >>= fun a ↦ g a >>= fun b ↦ pure (a, b)) >>= fun r ↦ f r.1 r.2 : ClapM p γ) :=
  clapM_ext fun n σ ↦ by
    rw [run_liftM_bind, run_liftM_bind, run_liftM_bind]
    rfl

end Clap.SoundComplete
