import Clap.SoundComplete.FpMul.Sound
import Clap.SoundComplete.FpMul.Honest
import Clap.SoundComplete.FpMul.Computes

/-! The honest fpmul block makes every row of fpmul zero. -/

namespace Clap.SoundComplete

variable {p : ℕ}

/-! ### The honest block -/

/-- The bits of each value of `v`, the last value first, as the range checks write them. -/
def rcBits (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : Array (ZMod p) :=
  v.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) #[]

/-- The honest fpmul block on limb values, piece by piece. -/
def fpMulBlock [Fact p.Prime] (w : ℕ) {k : ℕ} (av bv pv : Vector (ZMod p) k) :
    Array (ZMod p) :=
  let qv := natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv)
  let rv := EvalSt.fpMulPureV w k av bv pv
  let ab := WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv
  let tv := (Vector.range (2 * k - 1)).map (ab - WitnessGenerator.toCompPoly pv *
    WitnessGenerator.toCompPoly qv - WitnessGenerator.toCompPoly rv).coeff
  rcBits w av ++ (rcBits w bv ++ (rcBits w pv ++ ((Array.range (2 * k - 1)).map ab.coeff ++
    (qv.toArray ++ (rcBits w qv ++ (rv.toArray ++ (rcBits w rv ++ (tv.toArray ++
      (WitnessGenerator.checkCarryZeroUnsafe #[] w tv ++
        WitnessGenerator.checkLtUnsafe #[] w rv pv)))))))))

/-- The fpmul witness is the honest block on the values the cache holds at the limbs. -/
theorem fpMulUnsafe_slices [Fact p.Prime] {k : ℕ} (cache : ValueCache p) (w : ℕ)
    (a b p' : Vector ExprRef k) :
    WitnessGenerator.fpMulUnsafe cache #[] w a b p' =
      fpMulBlock w (a.map (cache[·]!.get!)) (b.map (cache[·]!.get!))
        (p'.map (cache[·]!.get!)) := by
  simp only [fpMulBlock, rcBits, ← Array.append_assoc, ← bits_append,
    ← checkCarryZeroUnsafe_append, ← checkLtUnsafe_append, Array.append_empty]
  simp only [WitnessGenerator.fpMulUnsafe, WitnessGenerator.polyMult,
    WitnessGenerator.rangeCheckInputs, rangeCheckVec_eq, WitnessGenerator.allocRangeCheckedUnsafe,
    WitnessGenerator.allocUncheckedUnsafe, EvalSt.fpMulPureV, limbsVal, Vector.getElem_map,
    Fin.getElem_fin]

/-- The fpmul gate's witness is the honest block on the operand values. -/
theorem gateWitness_fpmul_block [Fact p.Prime] {k : ℕ} (w : ℕ) (a b p' : Vector ExprRef k)
    (val : ExprRef → ZMod p) :
    gateWitness (.fpmul w k a b p') val = fpMulBlock w (a.map val) (b.map val) (p'.map val) := by
  have hm : ∀ v : Vector ExprRef k, (∀ e ∈ v, e ∈ WitnessGenerator.gateArgs (.fpmul w k a b p')) →
      v.map ((valCache val (argsEnd (.fpmul w k a b p')))[·]!.get!) = v.map val :=
    fun v hv ↦ map_read fun e he ↦ getElem?_valCache_argsEnd (hv e he)
  simp only [gateWitness, WitnessGenerator.gateWitness]
  rw [fpMulUnsafe_slices, hm a fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
    hm b fun e he ↦ by simp [WitnessGenerator.gateArgs, he],
    hm p' fun e he ↦ by simp [WitnessGenerator.gateArgs, he]]

/-! ### Slots -/

/-- Slots that hold `X` from `s` hold it from any `s'` equal to `s`. -/
theorem SlotsHold.of_eq {Γ : VarStore p} {s s' : ℕ} {X : Array (ZMod p)} (h : SlotsHold Γ s X)
    (hs : s = s') : SlotsHold Γ s' X :=
  hs ▸ h

/-- Slots that hold a vector hold its entries. -/
theorem SlotsHold.vector {Γ : VarStore p} {s k : ℕ} {v : Vector (ZMod p) k}
    (h : SlotsHold Γ s v.toArray) (i : Fin k) : Γ[s + i]? = some v[i] := by
  simpa using h i (by simp)

/-- The bits of a list of values take `w` slots per value. -/
theorem size_foldr_bits (w : ℕ) : ∀ l : List (ZMod p),
    (l.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) #[]).size = l.length * w
  | [] => by simp
  | x :: l => by
    simp only [List.foldr_cons, Array.size_append, size_foldr_bits w l, Vector.size_toArray,
      List.length_cons]
    ring

/-- The bits of `v` take `k * w` slots. -/
theorem size_rcBits (w : ℕ) {k : ℕ} (v : Vector (ZMod p) k) : (rcBits w v).size = k * w := by
  rw [rcBits, ← Vector.foldr_toList, size_foldr_bits, Vector.length_toList]

/-- check_lt's witness from a trace is that trace, then its witness from the empty trace. -/
theorem check_lt_wg'_init (w k : ℕ) (tr : Array (ZMod p)) (L : ZMod p)
    (t₀ t₁ : Vector (ZMod p) k) (sh : Array (ZMod p)) :
    WitnessGenerator.check_lt_wg' tr w L t₀ t₁ sh =
      tr ++ WitnessGenerator.check_lt_wg' #[] w L t₀ t₁ sh := by
  simpa using check_lt_wg'_append w k tr #[] L t₀ t₁ sh

/-- A list of length `m` is its entries read over `Fin m`. -/
theorem map_eq_finRange_getD {α β : Type} (g : α → β) (d : α) {m : ℕ} (l : List α)
    (hl : l.length = m) : l.map g = (List.finRange m).map fun i : Fin m ↦ g (l.getD i d) := by
  subst hl
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_finRange, Fin.val_cast,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₁), Option.getD_some]

section Facts

variable [Fact p.Prime] {Γ : VarStore p}

/-! ### Range checks and polynomial rows -/

/-- Slots that hold the bits of values below `2 ^ w` make their range checks zero. -/
theorem rcVals_complete_list {w : ℕ} (hw : 2 ^ w ≤ p) :
    ∀ (l : List (ZMod p)) {n : ℕ}, (∀ x ∈ l, x.val < 2 ^ w) →
      SlotsHold Γ n (l.foldr (fun x trace ↦ trace ++ (num2bitsLsbPureV w x).toArray) #[]) →
        ∀ y ∈ rcVals Γ n w (l.map some), y = some 0
  | [], _, _, _ => by simp [rcVals]
  | x :: l, n, hl, hs => by
    simp only [List.foldr_cons] at hs
    rw [slotsHold_append, size_foldr_bits] at hs
    simp only [List.map_cons, rcVals, List.mem_append, List.length_map]
    rintro y (hy | hy)
    · exact rcVals_complete_list hw l (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)) hs.1 y hy
    · exact num2bitsVals_zero_iff.mpr ⟨⟨hl x List.mem_cons_self, hw⟩, fun i hi ↦
        hs.2 i (by simpa using hi)⟩ y hy

/-- Slots that hold the bits of limbs below `2 ^ w` make their range checks zero. -/
theorem rcVals_complete {n w k : ℕ} {v : Vector (ZMod p) k} (hw : 2 ^ w ≤ p)
    (hv : ∀ x ∈ v, x.val < 2 ^ w) (hs : SlotsHold Γ n (rcBits w v)) :
    ∀ y ∈ rcVals Γ n w (List.ofFn fun i : Fin k ↦ some v[i]), y = some 0 := by
  have hl : (List.ofFn fun i : Fin k ↦ some v[i]) = v.toList.map some :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [rcBits, ← Vector.foldr_toList] at hs
  rw [hl]
  exact rcVals_complete_list hw v.toList (fun x hx ↦ hv x (Vector.mem_toList_iff.mp hx)) hs

/-- Slots that hold the coefficients of `a·b` make polyMult's rows zero. -/
theorem polyVals_complete {n k : ℕ} (av bv : Vector (ZMod p) k)
    (hab : ∀ j : Fin (2 * k - 1), Γ[n + j]? =
      some ((WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv).coeff j)) :
    ∀ y ∈ polyVals Γ n (fun i ↦ some av[i]) (fun i ↦ some bv[i]), y = some 0 := by
  simp only [polyVals, List.forall_mem_map, List.mem_range]
  intro x _
  have h := congrArg (Polynomial.eval (x : ZMod p)) (vpoly_toCompPoly_mul av bv)
  rw [Polynomial.eval_mul, eval_vpoly, eval_vpoly, eval_vpoly] at h
  rw [polyVal_of_some (u := fun i ↦ av[i]) (fun _ ↦ rfl),
    polyVal_of_some (u := fun i ↦ bv[i]) (fun _ ↦ rfl), polyVal_of_some hab]
  simp only [omul_some, osub_some, Option.some.injEq]
  linear_combination -h

/-- Slots that hold the honest `ab`, `t`, `q` and `r` make inner's rows zero. -/
theorem innerVals_complete {nab nt nq nr k : ℕ} (av bv pv qv rv : Vector (ZMod p) k)
    (hab : ∀ j : Fin (2 * k - 1), Γ[nab + j]? =
      some ((WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv).coeff j))
    (ht : ∀ j : Fin (2 * k - 1), Γ[nt + j]? =
      some ((WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv -
        WitnessGenerator.toCompPoly pv * WitnessGenerator.toCompPoly qv -
          WitnessGenerator.toCompPoly rv).coeff j))
    (hq : ∀ i : Fin k, Γ[nq + i]? = some qv[i]) (hr : ∀ i : Fin k, Γ[nr + i]? = some rv[i]) :
    ∀ y ∈ ((List.range (2 * k - 1)).map (innerVal (fun i : Fin (2 * k - 1) ↦ Γ[nab + i]?)
      (fun i : Fin (2 * k - 1) ↦ Γ[nt + i]?) (fun i ↦ some pv[i]) (fun i : Fin k ↦ Γ[nq + i]?)
        (fun i : Fin k ↦ Γ[nr + i]?))).reverse, y = some 0 := by
  simp only [List.mem_reverse, List.forall_mem_map, List.mem_range]
  intro x _
  have h1 := congrArg (Polynomial.eval (x : ZMod p)) (vpoly_toCompPoly_mul av bv)
  have h2 := congrArg (Polynomial.eval (x : ZMod p)) (vpoly_toCompPoly_rows av bv pv qv rv)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, eval_vpoly] at h1 h2
  rw [innerVal, polyVal_of_some ht, polyVal_of_some hab,
    polyVal_of_some (u := fun i ↦ pv[i]) (fun _ ↦ rfl), polyVal_of_some hq, polyVal_of_some hr]
  simp only [omul_some, oadd_some, osub_some, Option.some.injEq]
  linear_combination h2 - h1

/-! ### Carry rows -/

/-- The carry piece of the honest block is the carries, then the bits of the offset carries. -/
theorem checkCarryZeroUnsafe_empty {n : ℕ} (w : ℕ) (t : Vector (ZMod p) n) :
    WitnessGenerator.checkCarryZeroUnsafe #[] w t =
      (WitnessGenerator.carry w t.toList 0).toArray ++
        ((WitnessGenerator.carry w t.toList 0).map (· + 2 ^ (w + 1) * (n : ZMod p))).foldr
          (fun c trace ↦ trace ++ (num2bitsLsbPureV (w + Nat.clog 2 n + 2) c).toArray) #[] := by
  simp only [WitnessGenerator.checkCarryZeroUnsafe]
  rw [foldr_append]
  congr 1
  exact Array.ext' (by simp)

/-- An honest carry step in the slots makes its carry row and its range check zero. -/
theorem carryStepVals_complete {nc w n i m : ℕ} {tv : ℕ → Option (ZMod p)} {t c : ℕ → ZMod p}
    (hW : 2 ^ (w + Nat.clog 2 n + 2) ≤ p) (hti : tv i = some (t i))
    (hci : Γ[nc + i]? = some (c i)) (hcp : i ≠ 0 → Γ[nc + (i - 1)]? = some (c (i - 1)))
    (heq : (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i)
    (hrc : (c i + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2))
    (hs : SlotsHold Γ m
      (num2bitsLsbPureV (w + Nat.clog 2 n + 2) (c i + (n : ZMod p) * 2 ^ (w + 1))).toArray) :
    ∀ v ∈ carryStepVals Γ nc w n tv i m, v = some 0 := by
  simp only [carryStepVals, List.mem_cons, forall_eq_or_imp]
  refine ⟨?_, ?_⟩
  · split_ifs at heq ⊢ with hi0
    · rw [hti, hci, omul_some, osub_some, heq, sub_self]
    · rw [hti, hcp hi0, hci, oadd_some, omul_some, osub_some, heq, sub_self]
  · rw [hci, oadd_some]
    exact num2bitsVals_zero_iff.mpr ⟨⟨hrc, hW⟩, fun j hj ↦ hs j (by simpa using hj)⟩

/-- Honest carry steps in the slots make their rows zero. -/
theorem carryRowsVals_complete {nc w n : ℕ} {tv : ℕ → Option (ZMod p)} {t c : ℕ → ZMod p}
    (hW : 2 ^ (w + Nat.clog 2 n + 2) ≤ p) (ht : ∀ j < n, tv j = some (t j))
    (hc : ∀ i < n - 1, Γ[nc + i]? = some (c i))
    (heq : ∀ i < n - 1, (if i = 0 then t i else t i + c (i - 1)) = 2 ^ w * c i)
    (hrc : ∀ i < n - 1, (c i + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2)) :
    ∀ (is : List (Fin (n - 1))) {m : ℕ},
      SlotsHold Γ m ((is.map fun i : Fin (n - 1) ↦ c i + (n : ZMod p) * 2 ^ (w + 1)).foldr
        (fun x trace ↦ trace ++ (num2bitsLsbPureV (w + Nat.clog 2 n + 2) x).toArray) #[]) →
      ∀ v ∈ carryRowsVals Γ nc w n tv m is, v = some 0
  | [], _, _ => by simp [carryRowsVals]
  | i :: is, m, hs => by
    simp only [List.map_cons, List.foldr_cons, slotsHold_append, size_foldr_bits,
      List.length_map] at hs
    simp only [carryRowsVals, List.mem_append]
    have hi := i.isLt
    rintro v (hv | hv)
    · exact carryRowsVals_complete hW ht hc heq hrc is hs.1 v hv
    · exact carryStepVals_complete hW (ht i (by omega)) (hc i hi) (fun _ ↦ hc (i - 1) (by omega))
        (heq i hi) (hrc i hi) hs.2 v hv

/-- Honest carries in the slots make check_carry_zero's rows zero. -/
theorem carryVals_complete {nc w n : ℕ} {tv : ℕ → Option (ZMod p)} {t : ℕ → ZMod p}
    (hn : 0 < n) (hW : 2 ^ (w + Nat.clog 2 n + 2) ≤ p) (ht : ∀ j < n, tv j = some (t j))
    {cs : List (ZMod p)} (hcs : cs.length = n - 1)
    (heq : ∀ i < n - 1, (if i = 0 then t i else t i + cs.getD (i - 1) 0) = 2 ^ w * cs.getD i 0)
    (hrc : ∀ i < n - 1,
      (cs.getD i 0 + (n : ZMod p) * 2 ^ (w + 1)).val < 2 ^ (w + Nat.clog 2 n + 2))
    (hbase : t (n - 1) + (if n = 1 then 0 else cs.getD (n - 2) 0) = 0)
    (hs : SlotsHold Γ nc (cs.toArray ++ (cs.map (· + 2 ^ (w + 1) * (n : ZMod p))).foldr
      (fun c trace ↦ trace ++ (num2bitsLsbPureV (w + Nat.clog 2 n + 2) c).toArray) #[])) :
    ∀ v ∈ carryVals Γ nc w n tv, v = some 0 := by
  rw [slotsHold_append, List.size_toArray, hcs] at hs
  obtain ⟨hcarr, hbits⟩ := hs
  have hc : ∀ i < n - 1, Γ[nc + i]? = some (cs.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hcarr i (by simp; omega)
  have hmap : cs.map (· + 2 ^ (w + 1) * (n : ZMod p)) =
      (List.finRange (n - 1)).map fun i : Fin (n - 1) ↦
        cs.getD i 0 + (n : ZMod p) * 2 ^ (w + 1) := by
    rw [map_eq_finRange_getD _ 0 cs hcs]
    exact List.map_congr_left fun i _ ↦ by ring
  rw [hmap] at hbits
  rw [carryVals, if_neg (show n ≠ 0 by omega)]
  simp only [List.mem_append, List.mem_singleton]
  rintro v (hv | rfl)
  · exact carryRowsVals_complete (c := fun i ↦ cs.getD i 0) hW ht hc heq hrc _ hbits v hv
  · rw [ht (n - 1) (by omega)]
    by_cases hn1 : n = 1
    · rw [if_pos hn1] at hbase ⊢
      rw [oadd_some, hbase]
    · rw [if_neg hn1] at hbase ⊢
      rw [hc (n - 2) (by omega), oadd_some, hbase]

/-! ### Comparison rows -/

omit [Fact p.Prime] in
/-- check_lt's honest witness in the slots holds its shared flags after its `k` limb blocks. -/
theorem slotsHold_share {w : ℕ} : ∀ {k n : ℕ} {L : ZMod p} {t₀ t₁ : Vector (ZMod p) k}
    {sh : Array (ZMod p)}, SlotsHold Γ n (WitnessGenerator.check_lt_wg' #[] w L t₀ t₁ sh) →
      ∀ i (hi : i < sh.size), Γ[n + k * (w + 2) + i]? = some sh[i]
  | 0, n, L, t₀, t₁, sh, hs, i, hi => by
    simp only [WitnessGenerator.check_lt_wg', Array.empty_append] at hs
    simpa using hs i hi
  | k + 1, n, L, t₀, t₁, sh, hs, i, hi => by
    simp only [WitnessGenerator.check_lt_wg', Array.empty_append] at hs
    rw [check_lt_wg'_init, slotsHold_append] at hs
    have h := slotsHold_share hs.2 i (by simp; omega)
    rw [Array.getElem_push_lt hi] at h
    simp only [Array.size_append, Vector.size_toArray, List.size_toArray, List.length_cons,
      List.length_nil] at h
    rw [← h, Nat.succ_mul]
    congr 2
    omega

/-- The honest check_lt witness in the slots makes check_lt's rows zero from a flag that is `1`,
or `0` with `R < P`. -/
theorem ltVals_complete {w : ℕ} (hw : 2 ^ w ≤ p) :
    ∀ {k n s : ℕ} {L : ZMod p} {t₀ t₁ : Vector (ZMod p) k} {sh : Array (ZMod p)}
      {va vb : Fin k → Option (ZMod p)},
      (∀ i, va i = some t₀[i]) → (∀ i, vb i = some t₁[i]) → (∀ i : Fin k, t₁[i].val < 2 ^ w) →
      (L = 1 ∨ L = 0 ∧ limbsSum w (fun i ↦ t₀[i]) < limbsSum w (fun i ↦ t₁[i])) →
      s = n + k * (w + 2) + sh.size →
      SlotsHold Γ n (WitnessGenerator.check_lt_wg' #[] w L t₀ t₁ sh) →
      ∀ v ∈ ltVals Γ w n s (some L) va vb, v = some 0
  | 0, n, s, L, t₀, t₁, sh, va, vb, _, _, _, hL, _, _ => by
    simp [ltVals, ltFlag_base hL]
  | k + 1, n, s, L, t₀, t₁, sh, va, vb, hva, hvb, ht₁, hL, hs, hslots => by
    obtain ⟨hx, hL'⟩ := ltFlag_step hw (r := fun i ↦ t₀[i]) (p' := fun i ↦ t₁[i]) ht₁ hL rfl
    simp only [WitnessGenerator.check_lt_wg', Array.empty_append] at hslots
    rw [check_lt_wg'_init, slotsHold_append, slotsHold_append] at hslots
    obtain ⟨⟨hbits, hiz⟩, hrest⟩ := hslots
    simp only [Vector.size_toArray, Array.size_append, List.size_toArray, List.length_cons,
      List.length_nil] at hiz hrest
    have hrest' := hrest.of_eq (show n + (w + (0 + 1 + 1)) = n + w + 2 by omega)
    have hi : Γ[n + w]? = some (t₀[Fin.last k] - t₁[Fin.last k])⁻¹ := by
      simpa using hiz 0 (by simp)
    have ho : Γ[n + w + 1]? = some (if t₀[Fin.last k] - t₁[Fin.last k] = 0 then 1 else 0) := by
      simpa using hiz 1 (by simp)
    have hsh := slotsHold_share hrest' sh.size (by simp)
    rw [Array.getElem_push_eq, show n + w + 2 + k * (w + 2) + sh.size = s by
      rw [hs, Nat.succ_mul]; omega] at hsh
    simp only [ltVals, List.mem_append, List.mem_singleton]
    rintro v (((hv | hv) | rfl) | hv)
    · rw [hva, hvb] at hv
      simp only [limbInput, osub_some, oadd_some, omul_some] at hv
      exact num2bitsVals_zero_iff.mpr ⟨⟨hx, hw⟩, fun j hj ↦ hbits j (by simpa using hj)⟩ v hv
    · rw [hva, hvb, osub_some] at hv
      revert v
      generalize t₀[Fin.last k] - t₁[Fin.last k] = δ at hi ho ⊢
      by_cases hδ : δ = 0 <;> simp [isZeroVals, hi, ho, hδ]
    · rw [hsh, nextFlag, ho]
      simp [orVal]
    · rw [hsh] at hv
      refine ltVals_complete hw (t₀ := Vector.ofFn fun i ↦ t₀[i.castSucc])
        (t₁ := Vector.ofFn fun i ↦ t₁[i.castSucc]) (fun i ↦ by rw [hva]; simp)
        (fun i ↦ by rw [hvb]; simp) (fun i ↦ by simpa using ht₁ i.castSucc) ?_
        (by simp only [Array.size_push]; rw [hs, Nat.succ_mul]; omega)
        hrest' v hv
      simpa using hL'

/-! ### All rows -/

/-- Under fpmul's step the honest block makes every row of fpmul zero. -/
theorem fpMulVals_complete {n w k : ℕ} {av bv pv : Vector (ZMod p) k}
    (h : FpmulHolds w k av bv pv) (hs : SlotsHold Γ n (fpMulBlock w av bv pv)) :
    ∀ v ∈ fpMulVals Γ n w k (fun i ↦ some av[i]) (fun i ↦ some bv[i]) (fun i ↦ some pv[i]),
      v = some 0 := by
  obtain ⟨hk, hw, hW⟩ := fpmulHolds_bounds h
  have hlimb : ∀ v : Vector (ZMod p) k, (∀ x ∈ v, x.val < 2 ^ w) →
      ∀ i : Fin k, v[i].val < 2 ^ w := fun v hv i ↦ hv _ (Vector.getElem_mem i.isLt)
  obtain ⟨hq, -⟩ := quotient_spec h
  obtain ⟨hr, hR⟩ := fpMulPureV_spec h
  simp only [fpMulBlock] at hs
  rw [slotsHold_append, size_rcBits] at hs
  obtain ⟨hsa, hs⟩ := hs
  rw [slotsHold_append, size_rcBits] at hs
  obtain ⟨hsb, hs⟩ := hs
  rw [slotsHold_append, size_rcBits] at hs
  obtain ⟨hsp, hs⟩ := hs
  rw [slotsHold_append, Array.size_map, Array.size_range] at hs
  obtain ⟨hsab, hs⟩ := hs
  rw [slotsHold_append, Vector.size_toArray] at hs
  obtain ⟨hsq, hs⟩ := hs
  rw [slotsHold_append, size_rcBits] at hs
  obtain ⟨hsqb, hs⟩ := hs
  rw [slotsHold_append, Vector.size_toArray] at hs
  obtain ⟨hsr, hs⟩ := hs
  rw [slotsHold_append, size_rcBits] at hs
  obtain ⟨hsrb, hs⟩ := hs
  rw [slotsHold_append, Vector.size_toArray] at hs
  obtain ⟨hst, hs⟩ := hs
  rw [slotsHold_append, WitnessGenerator.fpMul.checkCarryZeroUnsafe_trace_size] at hs
  obtain ⟨hsc, hsl⟩ := hs
  set qv := natToLimbsV p w k (limbsVal w av * limbsVal w bv / limbsVal w pv) with hqv
  set rv := EvalSt.fpMulPureV w k av bv pv with hrv
  set T := WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv -
    WitnessGenerator.toCompPoly pv * WitnessGenerator.toCompPoly qv -
      WitnessGenerator.toCompPoly rv with hT
  have habv : ∀ j : Fin (2 * k - 1), Γ[n + 3 * (k * w) + j]? =
      some ((WitnessGenerator.toCompPoly av * WitnessGenerator.toCompPoly bv).coeff j) :=
    fun j ↦ by
      rw [(hsab.of_eq (show _ = n + 3 * (k * w) by omega)) j (by simp)]
      simp [Array.getElem_range]
  have hqv' : ∀ i : Fin k, Γ[n + 3 * (k * w) + (2 * k - 1) + i]? = some qv[i] :=
    (hsq.of_eq (by omega)).vector
  have hrv' : ∀ i : Fin k, Γ[n + 3 * (k * w) + (2 * k - 1) + k + k * w + i]? = some rv[i] :=
    (hsr.of_eq (by omega)).vector
  have htv : ∀ j < 2 * k - 1,
      Γ[n + 3 * (k * w) + (2 * k - 1) + k + k * w + k + k * w + j]? = some (T.coeff j) :=
    fun j hj ↦ by
      have := (hst.of_eq (show _ = n + 3 * (k * w) + (2 * k - 1) + k + k * w + k + k * w by
        omega)).vector ⟨j, hj⟩
      simpa using this
  have hRP : limbsSum w (fun i ↦ rv[i]) < limbsSum w (fun i ↦ pv[i]) := by
    show limbsVal w rv < limbsVal w pv
    rw [hR]
    exact Nat.mod_lt _ h.2.2.2.1
  simp only [fpMulVals, List.mem_append, or_imp, forall_and]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact rcVals_complete hw h.1 hsa
  · exact rcVals_complete hw h.2.1 hsb
  · exact rcVals_complete hw h.2.2.1 (hsp.of_eq (by omega))
  · exact polyVals_complete av bv habv
  · rw [congrArg List.ofFn (funext hqv')]
    exact rcVals_complete hw hq (hsqb.of_eq (by omega))
  · rw [congrArg List.ofFn (funext hrv')]
    exact rcVals_complete hw hr (hsrb.of_eq (by omega))
  · exact innerVals_complete av bv pv qv rv habv (fun j ↦ htv j j.isLt) hqv' hrv'
  · rw [checkCarryZeroUnsafe_empty, Vector.toList_map, Vector.toList_range] at hsc
    obtain ⟨heq, hrc, hbase⟩ := honest_carries h.2.2.2.2.2 hk (fun i ↦ av[i]) (fun i ↦ bv[i])
      (fun i ↦ pv[i]) (fun i ↦ qv[i]) (fun i ↦ rv[i]) (hlimb av h.1) (hlimb bv h.2.1)
      (hlimb pv h.2.2.1) (hlimb qv hq) (hlimb rv hr) (fpMulUnsafe_divMod h) T.coeff
      (vpoly_toCompPoly_rows av bv pv qv rv) _ (fun _ ↦ rfl)
    exact carryVals_complete (by omega) hW htv (by simp) heq hrc hbase (hsc.of_eq (by omega))
  · refine ltVals_complete hw hrv' (fun _ ↦ rfl) (hlimb pv h.2.2.1) (Or.inr ⟨rfl, hRP⟩)
      (by simp) (hsl.of_eq ?_)
    simp only [WitnessGenerator.num2bits.trace_capacity, Array.size_empty,
      if_neg (show 2 * k - 1 ≠ 0 by omega), Nat.mul_add, Nat.mul_one]
    omega

end Facts

end Clap.SoundComplete
