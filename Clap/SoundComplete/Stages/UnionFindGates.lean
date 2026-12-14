import Clap.SoundComplete.Stages.UnionFindKeys

/-! The gate equalities of `unionFind`, worth 0 on the honest trace of accepted inputs. -/

namespace Clap.SoundComplete

open ConstraintSystem
open EvalSt (stepConstraint)

variable {p : ℕ}

/-! ### Witnesses of gates with the same shape -/

/-- Gates with the same shape and the same operand values have the same witness. -/
theorem gateWitness_shape_congr [Fact p.Prime] {g g' : Gate} {val val' : ExprRef → ZMod p}
    (hs : Opt.UnionFind.shape g = Opt.UnionFind.shape g')
    (hv : (Gate.args g).map val = (Gate.args g').map val') :
    gateWitness g val = gateWitness g' val' := by
  cases g <;> cases g' <;> cases hs <;>
    simp only [Gate.args, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  · rfl
  · rw [gateWitness_share, gateWitness_share, hv]
  · rw [gateWitness_isZero, gateWitness_isZero, hv]
  · rw [gateWitness_num2bits, gateWitness_num2bits, hv]
  · rename_i w k a b p' a' b' p''
    simp only [List.map_append] at hv
    have hlen : ∀ (v : Vector ExprRef k) (f : ExprRef → ZMod p), (v.toList.map f).length = k :=
      fun v f ↦ by simp only [List.length_map, Vector.length_toList]
    obtain ⟨hab, hp⟩ := List.append_inj hv (by simp only [List.length_append, hlen])
    obtain ⟨ha, hb⟩ := List.append_inj hab (by rw [hlen, hlen])
    have hvec : ∀ (v v' : Vector ExprRef k), v.toList.map val = v'.toList.map val' →
        v.map val = v'.map val' := fun v v' h ↦ Vector.toList_inj.mp (by
        rw [Vector.toList_map, Vector.toList_map]; exact h)
    rw [gateWitness_fpmul_block, gateWitness_fpmul_block, hvec a a' ha, hvec b b' hb,
      hvec p' p'' hp]

/-! ### Repeated gates -/

/-- Every block that `reps` records holds a witness of its shape on the values of its keys. -/
def _root_.Clap.Opt.UnionFind.RepsSound [Fact p.Prime] (σ : HashConsSt p) (w : ℕ → ZMod p)
    (reps : Opt.UnionFind.Repeats) : Prop :=
  ∀ (sh : ℕ × List ℕ) (ids : List ℕ) (first : ℕ), reps[(sh, ids)]? = some first →
    ∃ (g : Gate) (val : ExprRef → ZMod p), Opt.UnionFind.shape g = sh ∧
      (Gate.args g).map val = ids.map (nodeVal σ w) ∧
      ∀ t < gateSlots g, w (first + t) = (gateWitness g val)[t]?.getD 0

/-- `repeated` keeps `RepsSound`, and its equalities are worth 0 when the slots hold the witness. -/
theorem _root_.Clap.Opt.UnionFind.RepsSound.repeated [Fact p.Prime] {σ : HashConsSt p}
    {w : ℕ → ZMod p} {reps : Opt.UnionFind.Repeats} (hr : Opt.UnionFind.RepsSound σ w reps)
    {g : Gate} {val : ExprRef → ZMod p} {ids : List ℕ} {start : ℕ}
    (hids : (Gate.args g).map val = ids.map (nodeVal σ w))
    (hs : ∀ t < gateSlots g, w (start + t) = (gateWitness g val)[t]?.getD 0) :
    (∀ e ∈ (Opt.UnionFind.repeated (p := p) reps g ids start).1, evalCoeffs w e = 0) ∧
      Opt.UnionFind.RepsSound σ w (Opt.UnionFind.repeated (p := p) reps g ids start).2 := by
  have hins :
      Opt.UnionFind.RepsSound σ w (reps.insertIfNew (Opt.UnionFind.shape g, ids) start) := by
    intro sh ids' first' h'
    rw [Std.HashMap.getElem?_insertIfNew] at h'
    split at h'
    · rename_i hc
      obtain rfl := Option.some.inj h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.mp hc.1)
      exact ⟨g, val, rfl, hids, hs⟩
    · exact hr sh ids' first' h'
  unfold Opt.UnionFind.repeated
  split
  · rename_i first reps' heq
    have hf : reps[(Opt.UnionFind.shape g, ids)]? = some first := by
      rw [← Std.HashMap.getThenInsertIfNew?_fst, heq]
    have hreps : reps' = reps.insertIfNew (Opt.UnionFind.shape g, ids) start := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    obtain ⟨g', val', hsh, hv', hs'⟩ := hr _ _ _ hf
    have hW : gateWitness g' val' = gateWitness g val :=
      gateWitness_shape_congr hsh (hv'.trans hids.symm)
    have hn : gateSlots g' = gateSlots g := Opt.UnionFind.gateSlots_of_shape hsh
    refine ⟨foldRange_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, evalCoeffs w e = 0)
      (fun e he ↦ absurd he (Array.not_mem_empty e)) (fun t eqs ht heqs e he ↦ ?_), hreps ▸ hins⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact heqs e he
    · have h1 := hs' t (hn ▸ ht)
      rw [hW] at h1
      simp only [evalCoeffs, one_mul, neg_one_mul, add_zero, h1, hs t ht, add_neg_cancel]
  · rename_i reps' heq
    have hreps : reps' = reps.insertIfNew (Opt.UnionFind.shape g, ids) start := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    exact ⟨fun e he ↦ absurd he (Array.not_mem_empty e), hreps ▸ hins⟩

/-! ### Constant operands -/

/-- The equalities of `constants` are worth 0 when ONE is 1 and the slots hold the witness. -/
theorem _root_.Clap.Opt.UnionFind.evalCoeffs_constants [Fact p.Prime] {w : ℕ → ZMod p}
    (h0 : w 0 = 1) {g : Gate} {val : ExprRef → ZMod p} {F : ExprRef → Option (Coefficients p)}
    (hF : ∀ e ∈ Gate.args g, ∀ f, F e = some f → termsValue w f = val e) {start : ℕ}
    (hs : ∀ t < gateSlots g, w (start + t) = (gateWitness g val)[t]?.getD 0) :
    ∀ e ∈ Opt.UnionFind.constants g (Gate.args g) ((Gate.args g).map F) start,
      evalCoeffs w e = 0 := by
  unfold Opt.UnionFind.constants
  dsimp only
  split
  · rename_i outputs heq
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp heq
    obtain ⟨hout, hsome⟩ := Opt.UnionFind.evalGate_constants hvs fun _ _ ↦ rfl
    have hval : ∀ e ∈ Gate.args g, ((F e).bind Opt.constantOf?).getD 0 = val e := by
      intro e he
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hsome e he)
      obtain ⟨f, hf, hfc⟩ := Option.bind_eq_some_iff.mp hc
      have := termsValue_of_constantOf? w hfc
      rw [h0, mul_one, hF e he f hf] at this
      rw [hc, Option.getD_some, this]
    rw [hout, gateWitness_congr hval]
    refine foldIdx_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, evalCoeffs w e = 0)
      (fun e he ↦ absurd he (Array.not_mem_empty e)) fun i hi eqs heqs e he ↦ ?_
    rcases Array.mem_push.mp he with he | rfl
    · exact heqs e he
    · have ht := hs i (size_gateWitness g val ▸ hi)
      rw [Array.getElem?_eq_getElem hi, Option.getD_some] at ht
      rw [eval_insertCoeff]
      simp only [evalCoeffs, one_mul, add_zero, h0, mul_one, ht, neg_add_cancel]
  · exact fun e he ↦ absurd he (Array.not_mem_empty e)

/-! ### Overlapping num2bits -/

/-- Every block that `widths` records holds the bits of its key's value, which fits its width. -/
def _root_.Clap.Opt.UnionFind.WidthsSound [Fact p.Prime] (σ : HashConsSt p) (w : ℕ → ZMod p)
    (widths : Opt.UnionFind.Widths) : Prop :=
  ∀ (ids : List ℕ) (before : Array (ℕ × ℕ)), widths[ids]? = some before → ∀ x ∈ before,
    ∃ v : ZMod p, ids.map (nodeVal σ w) = [v] ∧ v.val < 2 ^ x.1 ∧
      ∀ t < x.1, w (x.2 + t) = ((v.val / 2 ^ t % 2 : ℕ) : ZMod p)

/-- `overlap` keeps `WidthsSound`, and its equalities are worth 0 when the slots hold the bits. -/
theorem _root_.Clap.Opt.UnionFind.WidthsSound.overlap [Fact p.Prime] {σ : HashConsSt p}
    {w : ℕ → ZMod p} {widths : Opt.UnionFind.Widths} (hw : Opt.UnionFind.WidthsSound σ w widths)
    {wd : ℕ} {ids : List ℕ} {start : ℕ} {v : ZMod p} (hids : ids.map (nodeVal σ w) = [v])
    (hv : v.val < 2 ^ wd) (hs : ∀ t < wd, w (start + t) = ((v.val / 2 ^ t % 2 : ℕ) : ZMod p)) :
    (∀ e ∈ (Opt.UnionFind.overlap (p := p) widths wd ids start).1, evalCoeffs w e = 0) ∧
      Opt.UnionFind.WidthsSound σ w (Opt.UnionFind.overlap (p := p) widths wd ids start).2 := by
  have hbit : ∀ a t, v.val < 2 ^ a → a ≤ t → ((v.val / 2 ^ t % 2 : ℕ) : ZMod p) = 0 := by
    intro a t ha hat
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.two_pos hat))]
    simp only [Nat.zero_mod, Nat.cast_zero]
  have hins : Opt.UnionFind.WidthsSound σ w (widths.insertIfNew ids #[(wd, start)]) := by
    intro ids' before h' x hx
    rw [Std.HashMap.getElem?_insertIfNew] at h'
    split at h'
    · rename_i hc
      obtain rfl := Option.some.inj h'
      obtain rfl := beq_iff_eq.mp hc.1
      rw [List.mem_toArray, List.mem_singleton] at hx
      subst hx
      exact ⟨v, hids, hv, hs⟩
    · exact hw ids' before h' x hx
  unfold Opt.UnionFind.overlap
  split
  · rename_i widths' heq
    have hw' : widths' = widths.insertIfNew ids #[(wd, start)] := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    exact ⟨fun e he ↦ absurd he (Array.not_mem_empty e), hw' ▸ hins⟩
  · rename_i before widths' heq
    have hb : widths[ids]? = some before := by
      rw [← Std.HashMap.getThenInsertIfNew?_fst, heq]
    have hw' : widths' = widths.insertIfNew ids #[(wd, start)] := by
      rw [← Std.HashMap.getThenInsertIfNew?_snd, heq]
    have hbefore := hw ids before hb
    refine ⟨?_, ?_⟩
    · dsimp only
      refine foldIdx_inv (fun eqs : Array (Coefficients p) ↦ ∀ e ∈ eqs, evalCoeffs w e = 0)
        (fun e he ↦ absurd he (Array.not_mem_empty e)) fun i hi eqs heqs ↦ ?_
      obtain ⟨v₁, hv₁, hlt₁, hs₁⟩ := hbefore before[i] (Array.getElem_mem hi)
      rw [hids] at hv₁
      obtain rfl := (List.cons.inj hv₁).1
      split
      · exact heqs
      · refine foldRange_induction_from (fun _ eqs ↦ ∀ e ∈ eqs, evalCoeffs w e = 0)
          (foldRange_induction_from (fun _ eqs ↦ ∀ e ∈ eqs, evalCoeffs w e = 0)
            (foldRange_induction_from (fun _ eqs ↦ ∀ e ∈ eqs, evalCoeffs w e = 0) heqs ?_) ?_) ?_
        · intro t eqs' _ ht h' e he
          rcases Array.mem_push.mp he with he | rfl
          · exact h' e he
          · simp only [evalCoeffs, one_mul, neg_one_mul, add_zero, hs₁ t (by omega),
              hs t (by omega), add_neg_cancel]
        · intro t eqs' hlo ht h' e he
          rcases Array.mem_push.mp he with he | rfl
          · exact h' e he
          · simp only [evalCoeffs, one_mul, add_zero, hs₁ t ht, hbit wd t hv hlo]
        · intro t eqs' hlo ht h' e he
          rcases Array.mem_push.mp he with he | rfl
          · exact h' e he
          · simp only [evalCoeffs, one_mul, add_zero, hs t ht, hbit _ t hlt₁ hlo]
    · dsimp only
      split
      · exact hw' ▸ hins
      · intro ids' before' h' x hx
        rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · rename_i hc
          obtain rfl := Option.some.inj h'
          obtain rfl := beq_iff_eq.mp hc
          rcases Array.mem_push.mp hx with hx | rfl
          · exact hbefore x hx
          · exact ⟨v, hids, hv, hs⟩
        · exact (hw' ▸ hins) ids' before' h' x hx

/-! ### The gate sweep -/

/-- The id that `gateSweep` reads for node `r` is worth `r` when `r` is walked or past the heap. -/
theorem _root_.Clap.Opt.UnionFind.KeysSound.nodeVal_getD [Fact p.Prime] {σ : HashConsSt p}
    {w : ℕ → ZMod p} {keys : Opt.UnionFind.Keys p} (hk : Opt.UnionFind.KeysSound σ w keys)
    {r : ℕ} (hr : σ.size ≤ r ∨ r < keys.ids.size) :
    nodeVal σ w (keys.ids[r]?.getD (σ.size + r)) = nodeVal σ w r := by
  cases h : keys.ids[r]? with
  | some j => exact hk.ids r j h
  | none =>
    have hle : keys.ids.size ≤ r := Array.getElem?_eq_none_iff.mp h
    have hσ : σ.exprs.size ≤ r := by
      rcases hr with hr | hr
      · exact hr
      · omega
    rw [Option.getD_none, nodeVal_eq σ w (σ.size + r), nodeVal_eq σ w r,
      Array.getElem?_eq_none (show σ.exprs.size ≤ σ.size + r from Nat.le_add_right _ _),
      Array.getElem?_eq_none hσ]

/-- `gateSweep` keeps `Fixes` when ONE is 1 and the operands, slots and constraints match `val`. -/
theorem _root_.Clap.Opt.UnionFind.Fixes.gateSweep [Fact p.Prime] {circuit : Circuit}
    {σ : HashConsSt p} {n : ℕ} {w : ℕ → ZMod p} (h0 : w 0 = 1) (val : ℕ → ExprRef → ZMod p)
    (hops : ∀ i (hi : i < circuit.size), ∀ e ∈ Gate.args circuit[i], nodeVal σ w e = val i e)
    (hslots : ∀ i (hi : i < circuit.size), ∀ t < gateSlots circuit[i],
      w (Circuit.numVars (circuit.take i) n + 1 + t) = (gateWitness circuit[i] (val i))[t]?.getD 0)
    (hcon : ∀ i (hi : i < circuit.size), stepConstraint circuit[i] (val i))
    {θ : Opt.UnionFind.Subst p} (hθ : Opt.UnionFind.Fixes w θ.forms) :
    Opt.UnionFind.Fixes w (Opt.UnionFind.gateSweep circuit σ n θ).1.forms := by
  unfold Opt.UnionFind.gateSweep
  dsimp only
  refine foldIdx_of_inv
    (Q := fun acc : Opt.UnionFind.Subst p × Bool × Opt.UnionFind.Keys p × Opt.UnionFind.Repeats ×
      Opt.UnionFind.Widths × ℕ ↦ Opt.UnionFind.Fixes w acc.1.forms)
    (fun i acc ↦ Opt.UnionFind.Fixes w acc.1.forms ∧ Opt.UnionFind.KeysSound σ w acc.2.2.1 ∧
      acc.2.2.2.2.2 = Circuit.numVars (circuit.take i) n + 1 ∧
      Opt.UnionFind.RepsSound σ w acc.2.2.2.1 ∧ Opt.UnionFind.WidthsSound σ w acc.2.2.2.2.1)
    ⟨hθ, Opt.UnionFind.KeysSound.empty σ w, by simp only [Circuit.numVars, Array.extract_zero,
      List.map_toArray, List.map_nil, List.sum_toArray, List.sum_nil, add_zero],
      fun _ _ _ h' ↦ (by rw [Std.HashMap.getElem?_empty] at h'; cases h'),
      fun _ _ h' ↦ (by rw [Std.HashMap.getElem?_empty] at h'; cases h')⟩
    (fun i hi acc hP ↦ ?_) fun _ h' ↦ h'.1
  obtain ⟨θ, changed, keys, reps, widths, start⟩ := acc
  obtain ⟨hθ, hk, hst, hr, hw⟩ := hP
  dsimp only at hθ hk hst hr hw ⊢
  obtain ⟨hk', hθ', hsize⟩ := hk.foldRange h0 (acc := (keys, θ)) hθ
    (min σ.size ((Gate.args circuit[i]).foldl (fun m r ↦ max m (r + 1)) 0))
  dsimp only at hk' hθ' hsize
  generalize Opt.foldRange keys.ids.size
    (min σ.size ((Gate.args circuit[i]).foldl (fun m r ↦ max m (r + 1)) 0)) (keys, θ)
    (Opt.UnionFind.walkNode σ 1) = W at hk' hθ' hsize ⊢
  obtain ⟨keys', θ'⟩ := W
  dsimp only at hk' hθ' hsize ⊢
  have hids : ∀ r ∈ Gate.args circuit[i],
      nodeVal σ w (keys'.ids[r]?.getD (σ.size + r)) = val i r := by
    intro r hr'
    rw [hk'.nodeVal_getD ?_, hops i hi r hr']
    have := lt_foldl_max_key (fun r ↦ r) (fun m r ↦ max m (r + 1)) (fun _ _ ↦ rfl) 0 _ r hr'
    by_cases h : σ.size ≤ r
    · exact .inl h
    · exact .inr (by omega)
  have hmap : ((Gate.args circuit[i]).map fun r ↦ keys'.ids[r]?.getD (σ.size + r)).map
      (nodeVal σ w) = (Gate.args circuit[i]).map (val i) := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr' ↦ hids r hr'
  generalize (Gate.args circuit[i]).map (fun r ↦ keys'.ids[r]?.getD (σ.size + r)) = ids at hmap ⊢
  have hslot : ∀ t < gateSlots circuit[i],
      w (start + t) = (gateWitness circuit[i] (val i))[t]?.getD 0 := by
    intro t ht
    rw [hst]
    exact hslots i hi t ht
  have hF : ∀ e ∈ Gate.args circuit[i], ∀ f, keys'.forms[e]?.join = some f →
      termsValue w f = val i e := fun e he f hf ↦ (hk'.forms e f hf).trans (hops i hi e he)
  have hov : ∀ wd e', circuit[i] = .num2bits wd e' →
      (∀ e ∈ (Opt.UnionFind.overlap (p := p) widths wd ids start).1, evalCoeffs w e = 0) ∧
        Opt.UnionFind.WidthsSound σ w (Opt.UnionFind.overlap (p := p) widths wd ids start).2 := by
    intro wd e' hg
    have hc := hcon i hi
    rw [hg] at hc
    have hgs : gateSlots circuit[i] = wd := by rw [hg]; rfl
    refine hw.overlap (v := val i e') (by rw [hmap, hg]; rfl) hc.1 fun t ht ↦ ?_
    rw [hslot t (hgs ▸ ht), hg, gateWitness_num2bits, Vector.getElem?_toArray,
      Vector.getElem?_eq_getElem ht, Option.getD_some, num2bitsLsbPureV_getElem]
  refine ⟨Opt.UnionFind.Fixes.addAll hθ' ?_, hk', by rw [hst, numVars_take_succ hi]; omega, ?_, ?_⟩
  · intro e he
    rcases Array.mem_append.mp he with he | he
    · rcases Array.mem_append.mp he with he | he
      · split at he
        · exact absurd he (Array.not_mem_empty e)
        · exact (hr.repeated hmap.symm hslot).1 e he
      · split at he
        · exact absurd he (Array.not_mem_empty e)
        · exact Opt.UnionFind.evalCoeffs_constants h0 hF hslot e he
    · split at he
      · rename_i wd e' hg
        exact (hov wd e' hg).1 e he
      · exact absurd he (Array.not_mem_empty e)
  · split
    · exact hr
    · exact (hr.repeated hmap.symm hslot).2
  · split
    · rename_i wd e' hg
      exact (hov wd e' hg).2
    · exact hw

/-! ### The honest witness -/

/-- On the honest trace the slots of gate `i` hold its witness on the model's operand values. -/
theorem fullWires_honestTrace_block [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (x : Vector (ZMod p) n) {i : ℕ} (hi : i < circuit.size) {t : ℕ}
    (ht : t < gateSlots circuit[i]) :
    fullWires (honestTrace circuit σ x.toArray) (Circuit.numVars (circuit.take i) n + 1 + t) =
      (gateWitness circuit[i] fun e ↦
        ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0)[t]?.getD 0 := by
  rw [fullWires, if_neg (by omega), show Circuit.numVars (circuit.take i) n + 1 + t - 1 =
    Circuit.numVars (circuit.take i) n + t by omega, getElem?_honestTrace_block hi ht]

/-- On the honest trace and the heap of `toCs`, each operand of gate `i` has its model value. -/
theorem nodeVal_honestTrace [Fact p.Prime] {circuit : Circuit} {σ : HashConsSt p} {n : ℕ}
    (hr : circuit.ReadsAllocated σ n) (x : Vector (ZMod p) n) {i : ℕ} (hi : i < circuit.size)
    {e : ExprRef} (he : e ∈ Gate.args circuit[i]) :
    nodeVal (circuit.toCs σ n).σ (fullWires (honestTrace circuit σ x.toArray)) e =
      ([[traceStore x.toArray, σ, n|circuit.take i]ₑ.varStore, σ|e]).getD 0 := by
  obtain ⟨σs, rows, h0, hN, hrun, hmono, hmem⟩ := toCs_blocks circuit σ n
  have hx0 : MonotonicExt (remapVars (offsetIdx circuit) n σ) (circuit.toCs σ n).σ := by
    rw [← h0, ← hN]
    exact hmono 0 circuit.size (Nat.zero_le _) le_rfl
  refine nodeVal_of_eval (fun s y hs ↦ ?_) e _ (operandsEval_honestTrace hr x hi hx0 e he).2
  rw [getElem?_traceStore] at hs
  simp only [fullWires, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    add_tsub_cancel_right, hs, Option.getD_some]

end Clap.SoundComplete
