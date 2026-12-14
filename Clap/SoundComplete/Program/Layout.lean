import Clap.SoundComplete.Stages.FrontEnd
import Clap.Model.PublicInput
import Clap.Model.Convert.Vector

/-! The layout of an allocator. Its refs are the nodes of the input variables, in order. -/

namespace Clap.SoundComplete

open HashConsM Lang

variable {p : ℕ}

/-! ### Refs that are input variables -/

/-- Ref `e` of `σ` is the node of input variable `i`. -/
def IsVar (σ : HashConsSt p) (e : ExprRef) (i : ℕ) : Prop := *ₑ⦃e, σ⦄ = some (.v i)

theorem IsVar.wellFormed {σ : HashConsSt p} {e : ExprRef} {i : ℕ} (h : IsVar σ e i) :
    (⦃e, σ⦄ : Expr p).wellFormed :=
  Expr.wellFormed_iff_isSome.mpr (by rw [show *ₑ⦃e, σ⦄ = _ from h]; rfl)

/-- A variable node stays one in an extension of the heap. -/
theorem IsVar.mono {σ σ' : HashConsSt p} {e : ExprRef} {i : ℕ} (h : IsVar σ e i)
    (hx : MonotonicExt σ σ') : IsVar σ' e i := by
  unfold IsVar
  rw [← varSet.deref_eq_of_ref_eq_prefix (e₁ := ⦃e, σ⦄) (e₂ := ⦃e, σ'⦄) rfl h.wellFormed hx]
  exact h

/-- A variable node reads its variable. -/
theorem IsVar.varSet {σ : HashConsSt p} {e : ExprRef} {i : ℕ} (h : IsVar σ e i) :
    (⦃e, σ⦄ : Expr p).varSet = {i} := by
  unfold IsVar at h
  unfold Expr.varSet
  grind

/-- `mkVar i` returns the node of variable `i`. -/
theorem spec_mkVar_isVar (i : ℕ) (σ : HashConsSt p) :
    MonotonicSpec (mkVar i) σ fun σ' r ↦ IsVar σ' r i :=
  ⟨isPrefixOf_of_wellFormed wellFormed_mkVar, Expr.deref_mkVar_eq_some⟩

/-! ### Refs that lay out a range of variables -/

/-- The refs `es` are the nodes of the variables `k … k + m - 1`, in order. -/
def Lays (σ : HashConsSt p) (es : List ExprRef) (k m : ℕ) : Prop :=
  List.Forall₂ (IsVar σ) es (List.range' k m)

section Lays

variable {σ σ' : HashConsSt p} {es es₁ es₂ : List ExprRef} {e : ExprRef} {k m m₁ m₂ : ℕ}

theorem Lays.mono (h : Lays σ es k m) (hx : MonotonicExt σ σ') : Lays σ' es k m :=
  List.Forall₂.imp (fun _ _ h ↦ h.mono hx) h

theorem Lays.nil : Lays σ [] k 0 := List.Forall₂.nil

theorem Lays.singleton (h : IsVar σ e k) : Lays σ [e] k 1 := .cons h .nil

/-- Two layouts laid end to end. -/
theorem Lays.append (h₁ : Lays σ es₁ k m₁) (h₂ : Lays σ es₂ (k + m₁) m₂) :
    Lays σ (es₁ ++ es₂) k (m₁ + m₂) := by
  unfold Lays
  rw [← List.range'_append_1]
  exact List.rel_append h₁ h₂

theorem Lays.length (h : Lays σ es k m) : es.length = m := by
  simpa using List.Forall₂.length_eq h

theorem Lays.getElem (h : Lays σ es k m) (i : ℕ) (hi : i < es.length) : IsVar σ es[i] (k + i) := by
  have := (List.forall₂_iff_get.mp h).2 i hi (by simpa [h.length] using hi)
  simpa using this

/-- Elements of width one, laid one after another. -/
theorem Lays.flatten {β : Type} {toE : β → List ExprRef} :
    ∀ {bs : List β} {k n : ℕ},
      List.Forall₂ (fun b i ↦ Lays σ (toE b) i 1) bs (List.range' k n) →
        Lays σ (bs.map toE).flatten k n
  | [], k, n, h => by
    obtain rfl : n = 0 := by simpa using h.length_eq.symm
    exact Lays.nil
  | b :: bs, k, n, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨bs.length, by simpa using h.length_eq.symm⟩
    rw [List.range'_succ, List.forall₂_cons] at h
    rw [List.map_cons, List.flatten_cons, Nat.add_comm]
    exact h.1.append (Lays.flatten h.2)

end Lays

/-! ### Allocators -/

/-- From any index `k` and any heap, `alloc k` returns `k + m` and refs that lay out
`k … k + m - 1`. -/
def AllocLays {α : Type} (conv : Conversion p α) (m : ℕ) (alloc : ℕ → HashConsM p (α × ℕ)) :
    Prop :=
  ∀ k σ, MonotonicSpec (alloc k) σ fun σ' r ↦ r.2 = k + m ∧ Lays σ' (conv.toExprs r.1) k m

theorem allocLays_mkInputF : AllocLays (p := p) F.conversion 1 mkInputF := fun k σ ↦
  (spec_mkVar_isVar k σ).bind fun _ _ _ h ↦ .pure ⟨rfl, .singleton h⟩

theorem allocLays_mkInputFB : AllocLays (p := p) FB.conversion 1 mkInputFB := fun k σ ↦
  (spec_mkVar_isVar k σ).bind fun _ _ _ h ↦ .pure ⟨rfl, .singleton h⟩

/-! ### `Vector.mapM` and `Vector.unzip` -/

theorem flatten_map_singleton {α : Type} (l : List α) : (l.map fun x ↦ [x]).flatten = l := by
  rw [← List.flatMap_def, List.flatMap_singleton']

/-- The loop of the vector allocators lays out `n` elements of width one from index `k` on. -/
theorem spec_mapM_unzip {β : Type} {conv : Conversion p β} {alloc : ℕ → HashConsM p (β × ℕ)}
    (h : AllocLays conv 1 alloc) (n k : ℕ) (σ : HashConsSt p) :
    MonotonicSpec (Vector.unzip <$> ((Vector.range n).map (· + k)).mapM alloc) σ fun σ' r ↦
      Lays σ' (r.1.toList.map conv.toExprs).flatten k n := by
  have hl : ((Vector.range n).map (· + k)).toList = List.range' k n := by
    rw [Vector.toList_map, Vector.toList_range, List.range'_eq_map_range]
    exact List.map_congr_left fun _ _ ↦ Nat.add_comm _ _
  have hm := MonotonicSpec.mapM (f := alloc) (P := fun _ _ ↦ True)
    (R := fun σ' r x ↦ Lays σ' (conv.toExprs r.1) x 1) (fun _ _ _ _ h ↦ h)
    (fun _ _ _ _ hx h ↦ h.mono hx) (fun x σ _ ↦ (h x σ).imp fun _ _ _ h ↦ h.2)
    ((Vector.range n).map (· + k)).toList σ (fun _ _ ↦ trivial)
  refine MonotonicSpec.map ((MonotonicSpec.vector_mapM hm).imp fun σ' rs _ hrs ↦ ?_)
  rw [hl] at hrs
  have : (Vector.unzip rs).1.toList = rs.toList.map Prod.fst := by
    simp [Vector.unzip, Vector.toList]
  rw [this, List.map_map]
  exact Lays.flatten (toE := conv.toExprs ∘ Prod.fst) hrs

/-- The loop for elements that are one ref each. -/
theorem spec_mapM_unzip_refs {conv : Conversion p ExprRef} {alloc : ℕ → HashConsM p (ExprRef × ℕ)}
    (h : AllocLays conv 1 alloc) (he : ∀ e, conv.toExprs e = [e]) (n k : ℕ) (σ : HashConsSt p) :
    MonotonicSpec (Vector.unzip <$> ((Vector.range n).map (· + k)).mapM alloc) σ fun σ' r ↦
      Lays σ' r.1.toList k n :=
  (spec_mapM_unzip h n k σ).imp fun _ r _ h ↦ by
    rwa [show conv.toExprs = fun e ↦ [e] from funext he, flatten_map_singleton] at h

theorem allocLays_mkInputVectorF (n : ℕ) :
    AllocLays (p := p) FVec.conversion n (mkInputVectorF · n) := fun k σ ↦
  (spec_mapM_unzip_refs allocLays_mkInputF (fun _ ↦ rfl) n k σ).bind fun _ ⟨_, _⟩ _ h ↦
    .pure ⟨rfl, h⟩

/-! ### The layout of a program -/

/-- Run from the empty heap, `ap.allocate` gives refs that are the nodes of the variables
`0 … ap.numAlloc - 1`, in the order of `conv.toExprs`. -/
def _root_.Clap.AllocatedProgram.LaysOut (ap : AllocatedProgram p)
    (conv : Conversion p ap.InputT) : Prop :=
  Lays (ap.allocate.run (HashConsSt.empty p)).2
    (conv.toExprs (ap.allocate.run (HashConsSt.empty p)).1) 0 ap.numAlloc

theorem laysOut_of_spec {ap : AllocatedProgram p} {conv : Conversion p ap.InputT}
    (h : MonotonicSpec ap.allocate (HashConsSt.empty p) fun σ' a ↦
      Lays σ' (conv.toExprs a) 0 ap.numAlloc) : ap.LaysOut conv :=
  h.2

/-- Refs that lay out `0 … n - 1` convert to any value whose conversion is the input vector, in
the store of that vector. -/
theorem Lays.converts {α : Type} {conv : Conversion p α} {σ : HashConsSt p} {a : α} {n : ℕ}
    (hl : Lays σ (conv.toExprs a) 0 n) {x : Vector (ZMod p) n} {v : conv.IdealT}
    (hv : conv.conversion v = x.toList) :
    Converts conv ⟨traceStore x.toArray, σ, n⟩ a v := by
  have hlen : (conv.toExprs a).length = n := hl.length
  have hvar : ∀ i : Fin (conv.toExprs a).length, IsVar σ (conv.toExprs a)[i] i := fun i ↦ by
    simpa using hl.getElem i i.2
  refine ⟨by rw [hv, hlen]; simp, fun i j hj ↦ ?_, fun i ↦ (hvar i).wellFormed, fun i ↦ ?_⟩
  · rw [(hvar i).varSet] at hj
    obtain rfl : j = i := hj
    exact hlen ▸ i.2
  · show [traceStore x.toArray|⦃(conv.toExprs a)[i], σ⦄] = _
    rw [eval_eq_evalRec (hvar i).wellFormed, evalRec_eq_of_deref_eq_some_v (hvar i),
      getElem?_traceStore]
    simp [hv]

end Clap.SoundComplete
