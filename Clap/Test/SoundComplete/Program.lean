import Clap.Lang.Core.FB.assertBool
import Clap.Lang.Core.FUnit.assert_eq
import Clap.SoundComplete.Examples.RangeCheckedLessThan
import Clap.SoundComplete.Program.Plain

/-! The bridge from a program's `convertsM` to its R1CS, on `rangeCheckedLessThanProgram`, on the
same program with no `AllocatedProgram`, and on a program with a private bit that is checked or
not. -/

namespace Clap.Test.SoundComplete.Program

open Clap.SoundComplete Clap.Serialize Clap.Lang HashConsM

variable {p : ℕ}

/-! ### `rangeCheckedLessThanProgram` -/

section RangeCheckedLessThan

variable [Fact p.Prime] {w : ℕ} [HasTrace (rangeCheckedLessThanProgram (p := p) w).toClapM]
  {passes : Opt.Passes} {r : R1CSv1}

/-- A witness of the R1CS of `rangeCheckedLessThanProgram` has its inputs in range and in order. -/
theorem rangeCheckedLessThan_r1cs (hw : lessThan.OffsetFits p w)
    (hc : compile (rangeCheckedLessThanProgram (p := p) w).toClapM 2 0 passes = .ok r)
    {v : ℕ → ZMod p} (hv : r.Sat v) :
    (v 1).val < 2 ^ w ∧ (v 2).val < 2 ^ w ∧ (v 1).val < (v 2).val :=
  r1cs_reading (rangeCheckedLessThanProgram.models hw) hc rfl hv (v := (v 1, v 2)) rfl

/-- The R1CS of `rangeCheckedLessThanProgram` accepts exactly the public inputs that are in range
and in order. -/
theorem rangeCheckedLessThan_accepts (hw : lessThan.OffsetFits p w)
    (hc : compile (rangeCheckedLessThanProgram (p := p) w).toClapM 2 0 passes = .ok r)
    {pub : ℕ → ZMod p} :
    r.Accepts pub ↔ (pub 0).val < 2 ^ w ∧ (pub 1).val < 2 ^ w ∧ (pub 0).val < (pub 1).val := by
  rw [r1cs_accepts_iff (rangeCheckedLessThanProgram.models hw) onto_FPair.shaped width_FPair hc
    rfl]
  constructor
  · rintro ⟨⟨a, b⟩, hs, hpub⟩
    obtain rfl : a = pub 0 := by simpa using hpub 0 (by omega)
    obtain rfl : b = pub 1 := by simpa using hpub 1 (by omega)
    exact hs
  · intro hs
    refine ⟨(pub 0, pub 1), hs, fun i hi ↦ ?_⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl

/-- On inputs in range and in order the witness generator gives the R1CS of `compile` and a
witness of it that carries them. -/
theorem rangeCheckedLessThan_complete (hw : lessThan.OffsetFits p w)
    (hc : compile (rangeCheckedLessThanProgram (p := p) w).toClapM 2 0 passes = .ok r)
    {a b : ZMod p} (hs : a.val < 2 ^ w ∧ b.val < 2 ^ w ∧ a.val < b.val) :
    ∃ wt, compileWithWitness (rangeCheckedLessThanProgram (p := p) w).toClapM #[a, b] #[] passes =
        .ok (r, wt) ∧
      r.Sat (wireValue p wt) ∧ wireValue p wt 1 = a ∧ wireValue p wt 2 = b := by
  obtain ⟨wt, h, hsat, hin⟩ :=
    r1cs_complete (rangeCheckedLessThanProgram.models hw) hc rfl (v := (a, b)) hs rfl
  exact ⟨wt, h, hsat, hin 0 (by simp), hin 1 (by simp)⟩

end RangeCheckedLessThan

/-! ### The same program with no `AllocatedProgram` -/

/-- An input variable. -/
def var (i : ℕ) : ClapM p (F p) := liftM (mkVar (p := p) i)

/-- `rangeCheckedLessThan w` on inputs `0` and `1`. -/
def plainRCLT (w : ℕ) : ClapM p Unit := do
  let a ← var 0
  let b ← var 1
  rangeCheckedLessThan w a b

/-- The plain program is the allocated program. -/
theorem plainRCLT_eq (w : ℕ) :
    plainRCLT (p := p) w = (rangeCheckedLessThanProgram (p := p) w).toClapM :=
  clapM_ext fun n σ ↦ by
    unfold plainRCLT var AllocatedProgram.toClapM
    rw [run_liftM_bind, run_liftM_bind, run_liftM_bind]
    rfl

/-- A witness of the R1CS of the plain program has its inputs in range and in order, under any
`HasTrace` instance. -/
theorem plainRCLT_r1cs [Fact p.Prime] {w : ℕ} (hw : lessThan.OffsetFits p w)
    [HasTrace (plainRCLT (p := p) w)] {passes : Opt.Passes} {r : R1CSv1}
    (hc : compile (plainRCLT (p := p) w) 2 0 passes = .ok r) {v : ℕ → ZMod p} (hv : r.Sat v) :
    (v 1).val < 2 ^ w ∧ (v 2).val < 2 ^ w ∧ (v 1).val < (v 2).val :=
  rangeCheckedLessThan_r1cs hw ((compile_congr (by rw [plainRCLT_eq])).mp hc) hv

/-! ### A private bit, checked or not

The input is a public `a` and a private `b`, and the body asserts that `a` is the field image of
`b`. `unchecked` runs the body alone, and `checked` runs `assertBool b` first. -/

/-- `a` is the field image of the bit `b`. -/
def bitIs (a : F p) (b : FB p) : ClapM p Unit := assert_eq a b

/-- The typed spec, where `b` converts as a bit. -/
theorem bitIs.convertsM [p.AtLeastTwo] {state : ClapMState p} {a : F p} {b : FB p}
    {a_val : ZMod p} {b_val : Bool} (h_a : Converts F.conversion state a a_val)
    (h_b : Converts FB.conversion state b b_val) :
    ConvertsM FUnit.conversion (bitIs a b) state () (a_val = if b_val then 1 else 0) :=
  assert_eq.convertsM h_a (F.converts_of_FB_converts h_b)

/-- The raw spec, at any field element on `b`. -/
theorem bitIs.convertsM_unchecked [p.AtLeastTwo] {state : ClapMState p} {a b : F p}
    {a_val b_val : ZMod p} (h_a : Converts F.conversion state a a_val)
    (h_b : Converts F.conversion state b b_val) :
    ConvertsM FUnit.conversion (bitIs a b) state () (a_val = b_val) :=
  assert_eq.convertsM h_a h_b

/-! ### The two programs -/

/-- Public `a`, then private `b`. -/
def allocate : HashConsM p (F p × FB p) := do
  let a ← mkInputF 0
  let b ← mkInputFB a.2
  return (a.1, b.1)

/-- No check of `b`. -/
def unchecked : AllocatedProgram p where
  InputT := F p × FB p
  program := fun x ↦ bitIs x.1 x.2
  numAlloc := 2
  allocate := allocate

/-- `assertBool b` first. -/
def checked : AllocatedProgram p where
  InputT := F p × FB p
  program := fun x ↦ do
    FB.assertBool x.2
    bitIs x.1 x.2
  numAlloc := 2
  allocate := allocate

/-- The typed conversion of the input, a field element and a bit, which is not onto. -/
abbrev typed : Conversion p (F p × FB p) := F.conversion.prod FB.conversion

/-- The typed spec. -/
def TypedSpec (v : ZMod p × Bool) : Prop := v.1 = if v.2 then 1 else 0

/-- The allocator's refs are variables `0` and `1`, under the raw and the typed conversion alike. -/
theorem lays_allocate :
    MonotonicSpec (allocate (p := p)) (HashConsSt.empty p) fun σ' a ↦ Lays σ' [a.1, a.2] 0 2 :=
  (allocLays_mkInputF 0 _).bind fun _ _ _ ⟨hk, ha⟩ ↦
    (allocLays_mkInputFB _ _).bind fun _ _ hx ⟨_, hb⟩ ↦ .pure ((ha.mono hx).append (hk ▸ hb))

theorem unchecked_laysOut_raw : (unchecked (p := p)).LaysOut FPair.conversion :=
  laysOut_of_spec lays_allocate

theorem unchecked_laysOut_typed : (unchecked (p := p)).LaysOut typed :=
  laysOut_of_spec lays_allocate

theorem checked_laysOut_raw : (checked (p := p)).LaysOut FPair.conversion :=
  laysOut_of_spec lays_allocate

theorem two_ne (hp : 2 < p) : (2 : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 1 :=
  ⟨fun h ↦ bit_ne_two hp false (by simpa using h.symm),
    fun h ↦ bit_ne_two hp true (by simpa using h.symm)⟩

/-! ### `unchecked` -/

section Unchecked

/-- Under the onto conversion the model of `unchecked` says only `a = b`. -/
theorem unchecked_models_raw [p.AtLeastTwo] :
    (unchecked (p := p)).Models FPair.conversion.conversion fun v ↦ v.1 = v.2 :=
  models_of_convertsM unchecked_laysOut_raw fun h ↦
    bitIs.convertsM_unchecked (FPair.converts_fst h) (FPair.converts_snd h)

/-- Under the typed conversion the model of `unchecked` is the typed spec, and it is silent on the
input vectors that are not encodings. -/
theorem unchecked_models_typed [p.AtLeastTwo] :
    (unchecked (p := p)).Models typed.conversion TypedSpec :=
  models_of_convertsM unchecked_laysOut_typed fun h ↦
    bitIs.convertsM (Conversion.prod.converts_fst h rfl) (Conversion.prod.converts_snd h rfl)

/-- The model of `unchecked` accepts `(2, 2)`, which no typed value encodes. -/
theorem unchecked_not_shaped [p.AtLeastTwo] (hp : 2 < p) :
    ¬ (unchecked (p := p)).Shaped typed.conversion := fun h ↦ by
  obtain ⟨v, hv⟩ := h (inputOf [2, 2] rfl) ((unchecked_models_raw _ (2, 2) rfl).mpr rfl)
  have h2 : (if v.2 then (1 : ZMod p) else 0) = 2 := by
    have := congrArg (·[1]?) hv
    simpa [inputOf] using this
  exact bit_ne_two hp _ h2

variable [Fact p.Prime] [HasTrace (unchecked (p := p)).toClapM] {passes : Opt.Passes} {r : R1CSv1}

/-- A witness of `unchecked` whose input wires have the shape meets the typed spec. -/
theorem unchecked_r1cs_of_shape (hc : compile (unchecked (p := p)).toClapM 1 1 passes = .ok r)
    {w : ℕ → ZMod p} (hw : r.Sat w) {v : ZMod p × Bool}
    (hv : typed.conversion v = List.ofFn fun i : Fin (unchecked (p := p)).numAlloc ↦ w (i + 1)) :
    TypedSpec v :=
  r1cs_reading unchecked_models_typed hc rfl hw hv

/-- The R1CS of `unchecked` accepts every public input, since the prover picks the private wire. -/
theorem unchecked_accepts_all (hc : compile (unchecked (p := p)).toClapM 1 1 passes = .ok r)
    (pub : ℕ → ZMod p) : r.Accepts pub :=
  r1cs_accepts_of unchecked_models_raw hc rfl (v := (pub 0, pub 0)) rfl rfl fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rfl

/-- The R1CS of `unchecked` accepts exactly the public inputs that some pair with `a = b` starts
with, which is all of them. -/
theorem unchecked_accepts_iff (hc : compile (unchecked (p := p)).toClapM 1 1 passes = .ok r)
    {pub : ℕ → ZMod p} : r.Accepts pub ↔ ∃ v : ZMod p × ZMod p, v.1 = v.2 ∧ v.1 = pub 0 := by
  rw [r1cs_accepts_iff unchecked_models_raw onto_FPair.shaped width_FPair hc rfl]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using h 0 (by omega),
    fun h i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simpa using h

end Unchecked

/-! ### `checked` -/

section Checked

/-- The `convertsM` of `checked` under the onto conversion, the check and then the body's raw
spec. -/
theorem checked_convertsM [Fact p.Prime] {state : ClapMState p} {x : F p × F p}
    {v : ZMod p × ZMod p} (h : Converts FPair.conversion state x v) :
    ConvertsM FUnit.conversion ((checked (p := p)).program x) state ()
      ((v.2 = 0 ∨ v.2 = 1) ∧ v.1 = v.2) := by
  have hA := FB.assertBool.convertsM (FPair.converts_snd h)
  exact convertsM_bind_and (function := fun _ ↦ bitIs x.1 x.2) hA
    (bitIs.convertsM_unchecked (converts_skip hA (FPair.converts_fst h))
      (converts_skip hA (FPair.converts_snd h)))

/-- The same with the typed meaning under the check, where the body still enters with its raw
spec. -/
theorem checked_convertsM_cast [Fact p.Prime] {state : ClapMState p} {x : F p × F p}
    {v : ZMod p × ZMod p} (h : Converts FPair.conversion state x v) :
    ConvertsM FUnit.conversion ((checked (p := p)).program x) state ()
      ((v.2 = 0 ∨ v.2 = 1) ∧ TypedSpec (v.1, v.2 == 1)) := by
  have hA := FB.assertBool.convertsM (FPair.converts_snd h)
  refine convertsM_bind_guard (function := fun _ ↦ bitIs x.1 x.2) hA
    (bitIs.convertsM_unchecked (converts_skip hA (FPair.converts_fst h))
      (converts_skip hA (FPair.converts_snd h))) fun hb ↦ ?_
  rcases hb with hb | hb <;> simp [TypedSpec, hb]

/-- Under the onto conversion the model of `checked` is the check and the relation. -/
theorem checked_models_raw [Fact p.Prime] :
    (checked (p := p)).Models FPair.conversion.conversion
      fun v ↦ (v.2 = 0 ∨ v.2 = 1) ∧ v.1 = v.2 :=
  models_of_convertsM checked_laysOut_raw checked_convertsM

/-- Every input vector that the model of `checked` accepts is a typed encoding, by the check. -/
theorem checked_shaped [Fact p.Prime] : (checked (p := p)).Shaped typed.conversion :=
  shaped_of_models checked_models_raw onto_FPair fun v₀ h ↦
    ⟨(v₀.1, v₀.2 == 1), by rcases h.1 with hb | hb <;> simp [hb]⟩

/-- Under the typed conversion the model of `checked` is the typed spec. -/
theorem checked_models_typed [Fact p.Prime] :
    (checked (p := p)).Models typed.conversion TypedSpec :=
  models_of_models checked_models_raw (fun v ↦ (v.1, if v.2 then 1 else 0)) (fun _ ↦ rfl)
    fun v ↦ by obtain ⟨a, b⟩ := v; cases b <;> simp [TypedSpec]

variable [Fact p.Prime] [HasTrace (checked (p := p)).toClapM] {passes : Opt.Passes} {r : R1CSv1}

/-- The private wire of a witness of `checked` is `0` or `1`. -/
theorem checked_r1cs (hc : compile (checked (p := p)).toClapM 1 1 passes = .ok r)
    {w : ℕ → ZMod p} (hw : r.Sat w) : (w 2 = 0 ∨ w 2 = 1) ∧ w 1 = w 2 :=
  r1cs_reading checked_models_raw hc rfl hw (v := (w 1, w 2)) rfl

theorem checked_no_two (hp : 2 < p) (hc : compile (checked (p := p)).toClapM 1 1 passes = .ok r)
    {w : ℕ → ZMod p} (hw : r.Sat w) : w 2 ≠ 2 := fun h ↦ by
  obtain ⟨h0 | h1, -⟩ := checked_r1cs hc hw
  · exact (two_ne hp).1 (h ▸ h0)
  · exact (two_ne hp).2 (h ▸ h1)

/-- A witness of `checked` has a typed reading that meets the typed spec. -/
theorem checked_r1cs_typed (hc : compile (checked (p := p)).toClapM 1 1 passes = .ok r)
    {w : ℕ → ZMod p} (hw : r.Sat w) :
    ∃ v : ZMod p × Bool, typed.conversion v =
      (List.ofFn fun i : Fin (checked (p := p)).numAlloc ↦ w (i + 1)) ∧ TypedSpec v :=
  r1cs_sound checked_models_typed checked_shaped hc rfl hw

/-- The same on the file. -/
theorem checked_file_sound (hc : compile (checked (p := p)).toClapM 1 1 passes = .ok r)
    {w : ℕ → ZMod p} (hw : FileSat p r.layout w) :
    ∃ v : ZMod p × Bool, typed.conversion v =
      (List.ofFn fun i : Fin (checked (p := p)).numAlloc ↦ w (i + 1)) ∧ TypedSpec v :=
  file_sound checked_models_typed checked_shaped hc rfl hw

/-- From the `convertsM` of `checked` under the onto conversion, a witness carries a checked bit. -/
theorem checked_r1cs_of_convertsM (hc : compile (checked (p := p)).toClapM 1 1 passes = .ok r)
    {w : ℕ → ZMod p} (hw : r.Sat w) :
    ∃ v : ZMod p × ZMod p, FPair.conversion.conversion v =
      (List.ofFn fun i : Fin (checked (p := p)).numAlloc ↦ w (i + 1)) ∧
      (v.2 = 0 ∨ v.2 = 1) ∧ v.1 = v.2 :=
  r1cs_sound_of_convertsM checked_laysOut_raw checked_convertsM onto_FPair hc rfl hw

/-- The R1CS of `checked` accepts exactly the public inputs `0` and `1`. -/
theorem checked_accepts_iff (hc : compile (checked (p := p)).toClapM 1 1 passes = .ok r)
    {pub : ℕ → ZMod p} : r.Accepts pub ↔ pub 0 = 0 ∨ pub 0 = 1 := by
  rw [r1cs_accepts_iff checked_models_raw onto_FPair.shaped width_FPair hc rfl]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hb, hab⟩, hpub⟩
    have ha : a = pub 0 := by simpa using hpub 0 (by omega)
    have hab : a = b := hab
    subst hab
    exact ha ▸ hb
  · intro h
    refine ⟨(pub 0, pub 0), ⟨h, rfl⟩, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    rfl

end Checked

/-! ### A conversion of the wrong width

`short` has no encoding of two entries. It is not onto, and it is not a shape of `checked`, so
neither soundness top applies to it. -/

section Short

/-- A conversion of the input whose encodings are empty. -/
abbrev short : Conversion p (F p × FB p) where
  IdealT := Unit
  conversion _ := []
  toExprs x := [x.1, x.2]

theorem short_not_onto : ¬ Onto (short (p := p)).conversion 2 := fun h ↦ by
  obtain ⟨_, hv⟩ := h [0, 0] rfl
  simp at hv

/-- A model that accepts a value which no value of `enc` encodes is not shaped by `enc`. -/
theorem not_shaped_of_models {ap : AllocatedProgram p} {ι₀ ι : Type} {enc₀ : ι₀ → List (ZMod p)}
    {Spec₀ : ι₀ → Prop} {enc : ι → List (ZMod p)} (hm : ap.Models enc₀ Spec₀) {v₀ : ι₀}
    (hv₀ : Spec₀ v₀) (hlen : (enc₀ v₀).length = ap.numAlloc) (h : ∀ v, enc v ≠ enc₀ v₀) :
    ¬ ap.Shaped enc := fun hs ↦ by
  obtain ⟨v, hv⟩ := hs (inputOf _ hlen) ((hm (inputOf _ hlen) v₀ rfl).mpr hv₀)
  exact h v hv

/-- The model of `checked` accepts `(0, 0)`, which `short` does not encode. -/
theorem checked_not_shaped_short [Fact p.Prime] : ¬ (checked (p := p)).Shaped short.conversion :=
  not_shaped_of_models checked_models_raw (v₀ := (0, 0)) ⟨Or.inl rfl, rfl⟩ rfl fun _ ↦ by simp

end Short

end Clap.Test.SoundComplete.Program
