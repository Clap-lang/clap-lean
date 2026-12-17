import Clap.Asm.SHA256.Gadgets.rounds
import Clap.Asm.SHA256.Gadgets.messageSchedule
import Clap.Asm.SHA256.spec
import Clap.Model.Convert.Vector
import Clap.Lang.Data.FArray.normalized
import Clap.Lang.Data.FArray.ofBitVec
import Clap.Lang.Core.Combinators.foldlRange

namespace Clap.Lang

variable {p : ℕ} [Fact p.Prime] [Fact (3 < p)]

/-- The Davies–Meyer feedback: adds the original state back into the post-rounds state,
    word by word. Factored out of `compressBlock` so its `convertsM` proof (eight independent
    `addMod32` steps) stays a small, standalone chain — see `daviesMeyer.convertsM`. -/
def daviesMeyer (state state' : Vector (F32 p) 8) : ClapM p (Vector (F32 p) 8) := do
  let s0 ← addMod32 1 #v[state[0], state'[0]]
  let s1 ← addMod32 1 #v[state[1], state'[1]]
  let s2 ← addMod32 1 #v[state[2], state'[2]]
  let s3 ← addMod32 1 #v[state[3], state'[3]]
  let s4 ← addMod32 1 #v[state[4], state'[4]]
  let s5 ← addMod32 1 #v[state[5], state'[5]]
  let s6 ← addMod32 1 #v[state[6], state'[6]]
  let s7 ← addMod32 1 #v[state[7], state'[7]]
  return #v[s0, s1, s2, s3, s4, s5, s6, s7]

def compressBlock (state : Vector (F32 p) 8) (block : Vector (F32 p) 16) :
  ClapM p (Vector (F32 p) 8)
:= do
  let w ← messageSchedule block
  let state' ← sha256Rounds state w
  daviesMeyer state state'

namespace daviesMeyer

variable {clapState : ClapMState p}

private lemma sum_pair (a b : BitVec 32) : (#v[a, b] : Vector (BitVec 32) 2).sum = a + b := by
  rw [← Vector.sum_toList]
  simp [Vector.toList_mk, List.sum_cons, List.sum_nil]

/-- Literal-vector restatement of the pointwise Davies–Meyer sum, so the final assembly in
    `convertsM` can match the eight `addMod32.convertsM` outputs directly via `converts_vec8`. -/
private lemma ofFn_eq_sums (a b : Vector (BitVec 32) 8) :
    (Vector.ofFn fun i => a[i] + b[i]) =
      #v[(#v[a[0], b[0]]).sum, (#v[a[1], b[1]]).sum, (#v[a[2], b[2]]).sum, (#v[a[3], b[3]]).sum,
         (#v[a[4], b[4]]).sum, (#v[a[5], b[5]]).sum, (#v[a[6], b[6]]).sum, (#v[a[7], b[7]]).sum] := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [Vector.getElem_ofFn]

private lemma ofFn_eq_sums_toBits (a b : Vector (BitVec 32) 8) :
    (Vector.ofFn fun i => a[i] + b[i]).map BitVec.toBits =
      #v[(#v[a[0], b[0]]).sum.toBits, (#v[a[1], b[1]]).sum.toBits, (#v[a[2], b[2]]).sum.toBits,
         (#v[a[3], b[3]]).sum.toBits, (#v[a[4], b[4]]).sum.toBits, (#v[a[5], b[5]]).sum.toBits,
         (#v[a[6], b[6]]).sum.toBits, (#v[a[7], b[7]]).sum.toBits] := by
  rw [ofFn_eq_sums]
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]

-- Assembles 8 independent `Converts` facts into one `Converts` fact about the literal 8-vector,
-- mirroring `sha256Round.converts_vec8` (`Clap/Asm/SHA256/Gadgets/round.lean`) — kept local since
-- that one is private to a different namespace.
omit [Fact p.Prime] [Fact (3 < p)] in
private lemma converts_vec8 {β : Type} {C : Conversion p β} {state : ClapMState p}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : β} {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : C.IdealT}
    (h₀ : Converts C state x₀ v₀) (h₁ : Converts C state x₁ v₁) (h₂ : Converts C state x₂ v₂)
    (h₃ : Converts C state x₃ v₃) (h₄ : Converts C state x₄ v₄) (h₅ : Converts C state x₅ v₅)
    (h₆ : Converts C state x₆ v₆) (h₇ : Converts C state x₇ v₇) :
    Converts (C.vector 8) state #v[x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] #v[v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] :=
  Conversion.vector.converts_of_forall fun i ↦ by fin_cases i <;> assumption

omit [Fact (3 < p)] in
lemma convertsM
  (h_p : 2 ^ 33 ≤ p)
  {state state' : Vector (F32 p) 8}
  {state_val state'_val : Vector (BitVec 32) 8}
  (h_state : ∀ i : Fin 8, FArray.NormalizedWithValues clapState state[i] state_val[i])
  (h_state' : ∀ i : Fin 8, FArray.NormalizedWithValues clapState state'[i] state'_val[i]) :
  ConvertsM (FArray.conversion.vector 8) (daviesMeyer state state') clapState
    ((Vector.ofFn fun i => state_val[i] + state'_val[i]).map BitVec.toBits)
    True
:= by
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  have h_a0 := h_state 0; have h_a1 := h_state 1; have h_a2 := h_state 2; have h_a3 := h_state 3
  have h_a4 := h_state 4; have h_a5 := h_state 5; have h_a6 := h_state 6; have h_a7 := h_state 7
  have h_b0 := h_state' 0; have h_b1 := h_state' 1; have h_b2 := h_state' 2; have h_b3 := h_state' 3
  have h_b4 := h_state' 4; have h_b5 := h_state' 5; have h_b6 := h_state' 6; have h_b7 := h_state' 7
  dsimp only [FArray.NormalizedWithValues] at h_a0 h_a1 h_a2 h_a3 h_a4 h_a5 h_a6 h_a7 h_b0 h_b1 h_b2 h_b3 h_b4 h_b5 h_b6 h_b7
  unfold daviesMeyer
  dsimp only
  step addMod32.convertsM (cw := 1) (xs := #v[state[0], state'[0]])
    (xs_val := #v[state_val[0], state'_val[0]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a0, h_b0]) as s0
  step addMod32.convertsM (cw := 1) (xs := #v[state[1], state'[1]])
    (xs_val := #v[state_val[1], state'_val[1]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a1, h_b1]) as s1
  step addMod32.convertsM (cw := 1) (xs := #v[state[2], state'[2]])
    (xs_val := #v[state_val[2], state'_val[2]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a2, h_b2]) as s2
  step addMod32.convertsM (cw := 1) (xs := #v[state[3], state'[3]])
    (xs_val := #v[state_val[3], state'_val[3]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a3, h_b3]) as s3
  step addMod32.convertsM (cw := 1) (xs := #v[state[4], state'[4]])
    (xs_val := #v[state_val[4], state'_val[4]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a4, h_b4]) as s4
  step addMod32.convertsM (cw := 1) (xs := #v[state[5], state'[5]])
    (xs_val := #v[state_val[5], state'_val[5]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a5, h_b5]) as s5
  step addMod32.convertsM (cw := 1) (xs := #v[state[6], state'[6]])
    (xs_val := #v[state_val[6], state'_val[6]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a6, h_b6]) as s6
  step addMod32.convertsM (cw := 1) (xs := #v[state[7], state'[7]])
    (xs_val := #v[state_val[7], state'_val[7]]) (by norm_num) (by omega)
    (by intro j; fin_cases j; exacts [h_a7, h_b7]) as s7
  apply convertsM_pure
  · rw [ofFn_eq_sums_toBits]
    exact converts_vec8 h_s0 h_s1 h_s2 h_s3 h_s4 h_s5 h_s6 h_s7
  · simp

end daviesMeyer

namespace compressBlock

variable {clapState : ClapMState p}

lemma convertsM
  (h_p : 2 ^ 35 < p)
  {st : Vector (F32 p) 8}
  {block : Vector (F32 p) 16}
  {st_val : Vector (BitVec 32) 8}
  {w_val : Vector (BitVec 32) 16}
  (h_st : ∀ i : Fin 8, FArray.NormalizedWithValues clapState st[i] st_val[i])
  (h_block : ∀ i : Fin 16, FArray.NormalizedWithValues clapState block[i] w_val[i])
  :
  ConvertsM (FArray.conversion.vector 8) (compressBlock st block) clapState
    ((Spec.SHA256.compressBlock st_val w_val).map BitVec.toBits)
    True
:= by
  haveI : p.AtLeastTwo := ⟨(Fact.out : Nat.Prime p).two_le⟩
  have h_st0 := h_st 0; have h_st1 := h_st 1; have h_st2 := h_st 2; have h_st3 := h_st 3
  have h_st4 := h_st 4; have h_st5 := h_st 5; have h_st6 := h_st 6; have h_st7 := h_st 7
  dsimp only [FArray.NormalizedWithValues] at h_st0 h_st1 h_st2 h_st3 h_st4 h_st5 h_st6 h_st7
  unfold compressBlock
  dsimp only
  step messageSchedule.convertsM h_p h_block as w
  have h_w' : ∀ i : Fin 64,
      FArray.NormalizedWithValues w_state w_result[i] (Spec.SHA256.messageSchedule w_val)[i] :=
    fun i ↦ by simpa [Vector.getElem_map] using FArray.converts_vector_getElem h_w i.isLt
  clear h_w
  have h_st' : ∀ i : Fin 8, FArray.NormalizedWithValues w_state st[i] st_val[i] := fun i ↦ by
    fin_cases i
    exacts [h_st0, h_st1, h_st2, h_st3, h_st4, h_st5, h_st6, h_st7]
  step sha256Rounds.convertsM h_p h_st' h_w' as state'
  have h_state'_elem : ∀ i : Fin 8,
      FArray.NormalizedWithValues state'_state state'_result[i]
        (Spec.SHA256.sha256Rounds st_val (Spec.SHA256.messageSchedule w_val))[i] :=
    fun i ↦ by simpa [Vector.getElem_map] using FArray.converts_vector_getElem h_state' i.isLt
  clear h_state'
  -- `h_st'` was built at `w_state`, before the `sha256Rounds` step; `h_st0 .. h_st7` (bare facts)
  -- were auto-reframed to `state'_state` by that step, so rebuild the `∀`-wrapper from those.
  have h_st'' : ∀ i : Fin 8, FArray.NormalizedWithValues state'_state st[i] st_val[i] := fun i ↦ by
    fin_cases i
    exacts [h_st0, h_st1, h_st2, h_st3, h_st4, h_st5, h_st6, h_st7]
  -- `daviesMeyer state state'` is the final action of the `do` block directly (not wrapped in
  -- `pure`/`return`), so this closes via Skeleton 1 (`convertsM_of_convertsM`), not Skeleton 2.
  apply convertsM_of_convertsM (daviesMeyer.convertsM (by omega) h_st'' h_state'_elem)
  · rfl
  · simp

end compressBlock

end Clap.Lang
