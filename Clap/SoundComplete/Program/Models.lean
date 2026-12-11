import Clap.SoundComplete.Files
import Clap.SoundComplete.Program.Conversions

/-! From a program's `convertsM` to its R1CS. The model statement of a program, the bridge that
gives it from the allocator's layout and the program's `convertsM`, and the R1CS and file
corollaries. -/

namespace Clap.SoundComplete

open Serialize ConstraintSystem Lang

variable {p : ℕ}

/-! ### The model bridge -/

/-- `Spec` is what the model's constraints of `ap` say of the value that `enc` lays on the input
vector. -/
def _root_.Clap.AllocatedProgram.Models {ι : Type} (ap : AllocatedProgram p)
    (enc : ι → List (ZMod p)) (Spec : ι → Prop) : Prop :=
  ∀ (x : Vector (ZMod p) ap.numAlloc) (v : ι), enc v = x.toList → (ap.getConstraints x ↔ Spec v)

/-- The model statement from a `convertsM` of the program at the allocated refs and the input
states. -/
theorem models_of_convertsM_at {ap : AllocatedProgram p} {ι : Type} {enc : ι → List (ZMod p)}
    {Spec : ι → Prop}
    (hspec : ∀ (x : Vector (ZMod p) ap.numAlloc) (v : ι), enc v = x.toList →
      ConvertsM FUnit.conversion (ap.program (ap.allocate.run (HashConsSt.empty p)).1)
        ⟨traceStore x.toArray, (ap.allocate.run (HashConsSt.empty p)).2, ap.numAlloc⟩ ()
        (Spec v)) :
    ap.Models enc Spec :=
  fun x v hv ↦ (hspec x v hv).constraints

/-- The bridge. A layout of the allocator and a `convertsM` of the program at every state and ref
give the model statement. -/
theorem models_of_convertsM {ap : AllocatedProgram p} {conv : Conversion p ap.InputT}
    {Spec : conv.IdealT → Prop} (hlay : ap.LaysOut conv)
    (hspec : ∀ {state : ClapMState p} {a : ap.InputT} {v : conv.IdealT},
      Converts conv state a v → ConvertsM FUnit.conversion (ap.program a) state () (Spec v)) :
    ap.Models conv.conversion Spec :=
  models_of_convertsM_at fun _ _ hv ↦ hspec (Lays.converts hlay hv)

/-! ### The shape of the accepted inputs -/

/-- Every input vector that the model accepts is the encoding of some value. -/
def _root_.Clap.AllocatedProgram.Shaped {ι : Type} (ap : AllocatedProgram p)
    (enc : ι → List (ZMod p)) : Prop :=
  ∀ x : Vector (ZMod p) ap.numAlloc, ap.getConstraints x → ∃ v, enc v = x.toList

theorem Onto.shaped {ι : Type} {ap : AllocatedProgram p} {enc : ι → List (ZMod p)}
    (h : Onto enc ap.numAlloc) : ap.Shaped enc :=
  fun x _ ↦ h x.toList (by simp)

/-- The input vector that holds an encoding of the right length. -/
def inputOf {n : ℕ} (l : List (ZMod p)) (h : l.length = n) : Vector (ZMod p) n := ⟨l.toArray, h⟩

theorem toList_inputOf {n : ℕ} (l : List (ZMod p)) (h : l.length = n) : (inputOf l h).toList = l :=
  rfl

theorem getElem?_inputOf {n : ℕ} (l : List (ZMod p)) (h : l.length = n) (i : ℕ) :
    (inputOf l h)[i]? = l[i]? := by
  simp [inputOf]

theorem toArray_take_inputOf {n : ℕ} (l : List (ZMod p)) (h : l.length = n) (k : ℕ) :
    ((inputOf l h).take k).toArray = (l.take k).toArray := by
  simp [inputOf]

theorem toArray_drop_inputOf {n : ℕ} (l : List (ZMod p)) (h : l.length = n) {k : ℕ}
    (hk : k ≤ n) : ((inputOf l h).drop k).toArray = (l.drop k).toArray := by
  simp [inputOf]
  omega

/-- The shape obligation from a model under an onto encoding whose accepted values re-read under
the other encoding. -/
theorem shaped_of_models {ap : AllocatedProgram p} {ι₀ ι : Type} {enc₀ : ι₀ → List (ZMod p)}
    {Spec₀ : ι₀ → Prop} {enc : ι → List (ZMod p)} (hm : ap.Models enc₀ Spec₀)
    (honto : Onto enc₀ ap.numAlloc) (h : ∀ v₀, Spec₀ v₀ → ∃ v, enc v = enc₀ v₀) :
    ap.Shaped enc := fun x hx ↦ by
  obtain ⟨v₀, hv₀⟩ := honto x.toList (by simp)
  obtain ⟨v, hv⟩ := h v₀ ((hm x v₀ hv₀).mp hx)
  exact ⟨v, hv.trans hv₀⟩

/-- A model re-read through another encoding. -/
theorem models_of_models {ap : AllocatedProgram p} {ι₀ ι : Type} {enc₀ : ι₀ → List (ZMod p)}
    {Spec₀ : ι₀ → Prop} {enc : ι → List (ZMod p)} {Spec : ι → Prop} (hm : ap.Models enc₀ Spec₀)
    (f : ι → ι₀) (he : ∀ v, enc v = enc₀ (f v)) (hs : ∀ v, Spec₀ (f v) ↔ Spec v) :
    ap.Models enc Spec :=
  fun x v hv ↦ (hm x (f v) ((he v).symm.trans hv)).trans (hs v)

/-- A vector of two elements as a list. -/
theorem toList_eq_pair {α : Type} (x : Vector α 2) : [x[0], x[1]] = x.toList := by
  apply List.ext_getElem (by simp)
  intro i h₁ _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at h₁; omega
  all_goals simp

/-! ### The R1CS corollaries -/

section Corollaries

variable [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM] {ι : Type}
  {enc : ι → List (ZMod p)} {Spec : ι → Prop} {nPub nPrv : ℕ} {passes : Opt.Passes} {r : R1CSv1}

/-- Soundness. Every reading of the input wires of a witness meets the spec. -/
theorem r1cs_sound (hm : ap.Models enc Spec) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {w : ℕ → ZMod p} (hw : r.Sat w) {v : ι}
    (hv : enc v = List.ofFn fun i : Fin ap.numAlloc ↦ w (i + 1)) : Spec v :=
  (hm (Vector.ofFn fun i ↦ w (i + 1)) v (by rw [hv, Vector.toList_ofFn])).mp
    (compile_sound hn hc hw)

/-- Soundness with the reading. The input wires of a witness have a reading that meets the
spec. -/
theorem r1cs_sound_shaped (hm : ap.Models enc Spec) (hshape : ap.Shaped enc)
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc)
    {w : ℕ → ZMod p} (hw : r.Sat w) :
    ∃ v, enc v = (List.ofFn fun i : Fin ap.numAlloc ↦ w (i + 1)) ∧ Spec v := by
  obtain ⟨v, hv⟩ := hshape _ (compile_sound hn hc hw)
  rw [Vector.toList_ofFn] at hv
  exact ⟨v, hv, r1cs_sound hm hc hn hw hv⟩

/-- Completeness, C1. A value that meets the spec has a witness that carries its encoding. -/
theorem r1cs_complete_exists (hm : ap.Models enc Spec)
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc) {v : ι}
    (hv : Spec v) (hlen : (enc v).length = ap.numAlloc) :
    ∃ w : ℕ → ZMod p, r.Sat w ∧ ∀ i (hi : i < (enc v).length), w (i + 1) = (enc v)[i] := by
  obtain ⟨w, hw, hwx⟩ := compile_complete_exists hn hc ((hm (inputOf _ hlen) v rfl).mpr hv)
  exact ⟨w, hw, fun i hi ↦ hwx ⟨i, hlen ▸ hi⟩⟩

/-- Completeness, C3. On the encoding of a value that meets the spec, split at `nPub`,
`compileWithWitness` gives the R1CS of `compile` and a witness of it that carries the encoding. -/
theorem r1cs_complete (hm : ap.Models enc Spec) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {v : ι} (hv : Spec v)
    (hlen : (enc v).length = ap.numAlloc) :
    ∃ wt, compileWithWitness ap.toClapM ((enc v).take nPub).toArray ((enc v).drop nPub).toArray
        passes = .ok (r, wt) ∧
      r.Sat (wireValue p wt) ∧
      ∀ i (hi : i < (enc v).length), wireValue p wt (i + 1) = (enc v)[i] := by
  obtain ⟨wt, h, hsat, hin⟩ := compile_complete hn hc ((hm (inputOf _ hlen) v rfl).mpr hv)
  refine ⟨wt, ?_, hsat, fun i hi ↦ hin ⟨i, hlen ▸ hi⟩⟩
  rw [← toArray_take_inputOf _ hlen, ← toArray_drop_inputOf _ hlen (by omega)]
  exact h

/-- The witness generator succeeds, with the R1CS of `compile`, exactly on the values that meet
the spec. -/
theorem r1cs_witness_iff (hm : ap.Models enc Spec)
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc) {v : ι}
    (hlen : (enc v).length = ap.numAlloc) :
    (∃ wt, compileWithWitness ap.toClapM ((enc v).take nPub).toArray
      ((enc v).drop nPub).toArray passes = .ok (r, wt)) ↔ Spec v := by
  rw [← toArray_take_inputOf _ hlen, ← toArray_drop_inputOf _ hlen (by omega),
    compileWithWitness_ok_iff hn hc]
  exact hm (inputOf _ hlen) v rfl

/-- The verifier's view, backwards. The R1CS accepts the public part of a value that meets the
spec. -/
theorem r1cs_accepts_of (hm : ap.Models enc Spec) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {pub : ℕ → ZMod p} {v : ι} (hv : Spec v)
    (hlen : (enc v).length = ap.numAlloc) (hpub : ∀ i < nPub, (enc v)[i]? = some (pub i)) :
    r.Accepts pub :=
  (compile_accepts hn hc).mpr ⟨inputOf _ hlen, (hm (inputOf _ hlen) v rfl).mpr hv,
    fun i hi ↦ by rw [getElem?_inputOf]; exact hpub i hi⟩

/-- The verifier's view, forwards. Accepted public inputs are the public part of a value that
meets the spec. -/
theorem r1cs_accepts_shaped (hm : ap.Models enc Spec) (hshape : ap.Shaped enc)
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc)
    {pub : ℕ → ZMod p} (ha : r.Accepts pub) :
    ∃ v, Spec v ∧ (enc v).length = ap.numAlloc ∧ ∀ i < nPub, (enc v)[i]? = some (pub i) := by
  obtain ⟨x, hx, hxp⟩ := (compile_accepts hn hc).mp ha
  obtain ⟨v, hv⟩ := hshape x hx
  exact ⟨v, (hm x v hv).mp hx, by simp [hv], fun i hi ↦ by simpa [hv] using hxp i hi⟩

/-- The verifier's view as one statement, for a shaped encoding of fixed width. -/
theorem r1cs_accepts_iff (hm : ap.Models enc Spec) (hshape : ap.Shaped enc)
    (hwidth : Width enc ap.numAlloc) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {pub : ℕ → ZMod p} :
    r.Accepts pub ↔ ∃ v, Spec v ∧ ∀ i < nPub, (enc v)[i]? = some (pub i) :=
  ⟨fun ha ↦ (r1cs_accepts_shaped hm hshape hc hn ha).imp fun _ h ↦ ⟨h.1, h.2.2⟩,
    fun ⟨_, hv, hpub⟩ ↦ r1cs_accepts_of hm hc hn hv (hwidth _) hpub⟩

/-! ### The same on the files -/

/-- Soundness on the file. -/
theorem file_sound (hm : ap.Models enc Spec) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {w : ℕ → ZMod p}
    (hw : FileSat p r.layout w) {v : ι}
    (hv : enc v = List.ofFn fun i : Fin ap.numAlloc ↦ w (i + 1)) : Spec v :=
  r1cs_sound hm hc hn ((fileSat_layout (compile_wf hc)).mp hw) hv

/-- The verifier's view on the file, for a shaped encoding of fixed width. -/
theorem file_accepts_iff (hm : ap.Models enc Spec) (hshape : ap.Shaped enc)
    (hwidth : Width enc ap.numAlloc) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {pub : ℕ → ZMod p} :
    FileAccepts p r.layout pub ↔ ∃ v, Spec v ∧ ∀ i < nPub, (enc v)[i]? = some (pub i) := by
  rw [fileAccepts_layout (compile_wf hc)]
  exact r1cs_accepts_iff hm hshape hwidth hc hn

/-- Completeness on the files. -/
theorem file_complete (hm : ap.Models enc Spec) (hc : compile ap.toClapM nPub nPrv passes = .ok r)
    (hn : nPub + nPrv = ap.numAlloc) {v : ι} (hv : Spec v)
    (hlen : (enc v).length = ap.numAlloc) :
    ∃ wt, compileWithWitness ap.toClapM ((enc v).take nPub).toArray ((enc v).drop nPub).toArray
        passes = .ok (r, wt) ∧
      FileWitness p r.layout wt.layout ∧ readWtns wt.layout = .ok wt ∧
      ∀ i (hi : i < (enc v).length), wireValue p wt (i + 1) = (enc v)[i] := by
  obtain ⟨wt, h, hsat, hin⟩ := r1cs_complete hm hc hn hv hlen
  obtain ⟨hr, hw, hp, -, hnv, -⟩ := compileWithWitness_wf h
  exact ⟨wt, h, (fileWitness_layout hr hw).mpr ⟨hp, hnv, hsat⟩, readWtns_layout hw, hin⟩

end Corollaries

/-! ### From the program's `convertsM` -/

section ConvertsM

variable [Fact p.Prime] {ap : AllocatedProgram p} [HasTrace ap.toClapM]
  {conv : Conversion p ap.InputT} {Spec : conv.IdealT → Prop} {nPub nPrv : ℕ}
  {passes : Opt.Passes} {r : R1CSv1}

/-- Soundness from the program's `convertsM`. Every reading of the input wires of a witness meets
the spec. -/
theorem r1cs_sound_of_convertsM (hlay : ap.LaysOut conv)
    (hspec : ∀ {state : ClapMState p} {a : ap.InputT} {v : conv.IdealT},
      Converts conv state a v → ConvertsM FUnit.conversion (ap.program a) state () (Spec v))
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc)
    {w : ℕ → ZMod p} (hw : r.Sat w) {v : conv.IdealT}
    (hv : conv.conversion v = List.ofFn fun i : Fin ap.numAlloc ↦ w (i + 1)) : Spec v :=
  r1cs_sound (models_of_convertsM hlay hspec) hc hn hw hv

/-- Completeness from the program's `convertsM`. On the encoding of a value that meets the spec,
split at `nPub`, `compileWithWitness` gives the R1CS of `compile` and a witness of it that carries
the encoding. -/
theorem r1cs_complete_of_convertsM (hlay : ap.LaysOut conv)
    (hspec : ∀ {state : ClapMState p} {a : ap.InputT} {v : conv.IdealT},
      Converts conv state a v → ConvertsM FUnit.conversion (ap.program a) state () (Spec v))
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc)
    {v : conv.IdealT} (hv : Spec v) (hlen : (conv.conversion v).length = ap.numAlloc) :
    ∃ wt, compileWithWitness ap.toClapM ((conv.conversion v).take nPub).toArray
        ((conv.conversion v).drop nPub).toArray passes = .ok (r, wt) ∧
      r.Sat (wireValue p wt) ∧
      ∀ i (hi : i < (conv.conversion v).length), wireValue p wt (i + 1) = (conv.conversion v)[i] :=
  r1cs_complete (models_of_convertsM hlay hspec) hc hn hv hlen

/-- The verifier's view from the program's `convertsM`, for an onto conversion of fixed width. -/
theorem r1cs_accepts_iff_of_convertsM (hlay : ap.LaysOut conv)
    (hspec : ∀ {state : ClapMState p} {a : ap.InputT} {v : conv.IdealT},
      Converts conv state a v → ConvertsM FUnit.conversion (ap.program a) state () (Spec v))
    (honto : Onto conv.conversion ap.numAlloc) (hwidth : Width conv.conversion ap.numAlloc)
    (hc : compile ap.toClapM nPub nPrv passes = .ok r) (hn : nPub + nPrv = ap.numAlloc)
    {pub : ℕ → ZMod p} :
    r.Accepts pub ↔ ∃ v, Spec v ∧ ∀ i < nPub, (conv.conversion v)[i]? = some (pub i) :=
  r1cs_accepts_iff (models_of_convertsM hlay hspec) honto.shaped hwidth hc hn

end ConvertsM

end Clap.SoundComplete
