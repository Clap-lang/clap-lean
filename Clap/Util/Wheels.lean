import Mathlib.FieldTheory.Finite.Basic -- field operations

import Clap.Util.Primes

private def scanrAux {α β : Type} (f : α → β → β) (init : β) : List α → β × List β
  | []     => (init, [])
  | a :: l => let (acc, rs) := scanrAux f init l; (f a acc, acc :: rs)

private lemma scanrAux_length {α β : Type} (f : α → β → β) (init : β) (l : List α) :
    (scanrAux f init l).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [scanrAux, ih]

def Vector.scanr {α β : Type} {n} (f : α → β → β) (init : β) (v : Vector α n) : Vector β n :=
  ⟨⟨(scanrAux f init v.toList).2⟩, by simp [scanrAux_length]⟩

private def scanrMAux {m} {α β : Type} [Monad m] (f : α → β → m β) (init : β) :
  (l : List α) → m (β × { rs : List β // rs.length = l.length })
  | []     => pure (init, ⟨[], rfl⟩)
  | a :: l => do
    let (acc, rs) ← scanrMAux f init l
    pure (← f a acc, ⟨acc :: rs.1, by simp [rs.2]⟩)

/--
Unlike `List.scanrM`, `Vector.scanrM` doesn't return the first element in order to
keep the same length.

#eval List.scanrM (fun x y ↦ some (x + y)) 0 [3,2,1]
  -> [6, 3, 1, 0]

#eval Vector.scanrM (fun x y ↦ some (x + y)) 0 #v[3,2,1]
  -> [3, 1, 0]

-/
def Vector.scanrM {m} {α β : Type} {n} [Monad m] (f : α → β → m β) (init : β)
  (v : Vector α n) :
  m (Vector β n)
:= do
  let r ← scanrMAux f init v.toList
  pure ⟨⟨r.2.1⟩, by simp⟩

private def scanlAux {α β : Type} (f : β → α → β) (init : β) : List α → List β
  | []     => []
  | a :: l => init :: scanlAux f (f init a) l

private lemma scanlAux_length {α β : Type} (f : β → α → β) (init : β) (l : List α) :
    (scanlAux f init l).length = l.length := by
  induction l generalizing init with
  | nil => rfl
  | cons _ _ ih => simp [scanlAux, ih]

def Vector.scanl {α β : Type} {n} (f : β → α → β) (init : β) (v : Vector α n) : Vector β n :=
  ⟨⟨scanlAux f init v.toList⟩, by simp [scanlAux_length]⟩

/-- Every `Vector α (n+1)` is its head consed onto its tail. -/
lemma Vector.eq_cons {α : Type} {n} (v : Vector α (n + 1)) :
  v = (⟨⟨v[0] :: (v.tail.cast (by omega) : Vector α n).toList⟩, by simp⟩ : Vector α (n + 1))
:= by
  ext i hi
  rcases i with _ | i
  · simp
  · simp
    congr 1
    omega

@[simp]
lemma Vector.scanl_zero {α β : Type} (f : β → α → β) (init : β) :
  Vector.scanl f init (#v[] : Vector α 0) = #v[]
:= by
  unfold Vector.scanl scanlAux
  simp

lemma Vector.scanl_succ {α β : Type} {n} (f : β → α → β) (init : β) (a : α) (v : Vector α n) :
  Vector.scanl f init (⟨⟨a :: v.toList⟩, by simp⟩ : Vector α (n + 1)) =
  (⟨⟨init :: (Vector.scanl f (f init a) v).toList⟩, by simp⟩ : Vector β (n + 1))
:= by
  unfold Vector.scanl
  simp [scanlAux]

private def scanlMAux {m} {α β : Type} [Monad m] (f : β → α → m β) (init : β) :
  (l : List α) → m {rs : List β // rs.length = l.length}
  | []     => pure ⟨[], rfl⟩
  | a :: l => do
    pure ⟨init :: (← scanlMAux f (←f init a) l), by simp⟩

/--
Unlike `List.scanlM`, `Vector.scanlM` doesn't return the last element in order to
keep the same length.

List.scanlM (fun x y ↦ some (x + y)) 0 [1,2,3]
  -> [0, 1, 3, 6]
#eval Vector.scanlM (fun x y ↦ some (x + y)) 0 #v[1,2,3]
  -> #[0, 1, 3]

-/
def Vector.scanlM {m} {α β : Type} {n} [Monad m] (f : β → α → m β) (init : β)
  (v : Vector α n) :
  m (Vector β n)
:= do
  let r ← scanlMAux f init v.toList
  pure ⟨⟨r.1⟩, by simp⟩

@[simp]
lemma Vector.scanlM_zero {m} {α β : Type} [Monad m] [LawfulMonad m] (f : β → α → m β) (init : β) :
  Vector.scanlM f init (#v[] : Vector α 0) = pure #v[]
:= by
  unfold Vector.scanlM scanlMAux
  simp

lemma Vector.scanlM_succ {m} {α β : Type} [Monad m] [LawfulMonad m] {n} (f : β → α → m β)
    (init : β) (a : α) (v : Vector α n) :
  Vector.scanlM f init (⟨⟨a :: v.toList⟩, by simp⟩ : Vector α (n + 1)) = (do
    let acc ← f init a
    let rest ← Vector.scanlM f acc v
    pure (⟨⟨init :: rest.toList⟩, by simp⟩ : Vector β (n + 1)))
:= by
  unfold Vector.scanlM
  simp [scanlMAux]

/-- Entry `i` of an exclusive scan is the fold of the first `i` elements. -/
lemma Vector.getElem_scanl {α β : Type} (f : β → α → β) :
    ∀ {n : ℕ} (init : β) (v : Vector α n) (i : ℕ) (hi : i < n),
      (Vector.scanl f init v)[i] = (v.toList.take i).foldl f init
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, init, v, i, hi => by
    rw [Vector.eq_cons v, Vector.scanl_succ]
    rcases i with _ | i
    · simp
    · simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ]
      exact Vector.getElem_scanl f (f init v[0]) _ i (by omega)

namespace Clap

@[reducible]
def typ (a r : Type) : Nat → Type
  | 0     => r
  | n + 1 => a → typ a r n

@[reducible]
def curry {α β : Type} {n : Nat} (k : Vector α n → β) : typ α β n :=
  match n with
  | 0     => k #v[]
  | n + 1 => fun x => curry fun l => k ⟨⟨x :: l.toList⟩, by simp⟩

section

open Lean Meta

/--
This is abstracted over because the current implementation is the simplest approximation
that may (or may not) interfere with the context - if it does, it is easily fixable.

TODO(workaround) Currently a stopgap measure before we incorporate currying in a better way
The better way would involve systematically expressing `v : Vec n` as `#v[v[0], ... v[n-1]]`.
Thus, this will not be needed at all.
-/
def reduceCurry (goal : MVarId) : MetaM MVarId := goal.withContext do
  let ([goal], _) ← Elab.runTactic goal
    (←`(tactic|dsimp -zeta only
      [
        curry, Vector.toList_mk, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero
      ]))
    | throwError m!"`reduceCurry` failed in:\n{goal}"
  return goal

elab "reduce_curry" : tactic => Elab.Tactic.liftMetaTactic' reduceCurry

end

/-- Computes minimum number of bits necessary to represent the input. -/
def minBits (x : ℕ) : ℕ :=
  if x = 0 then 1 else
  let nb := Nat.log2 x
  if 2^nb ≤ x then nb + 1 else nb

def minBytes (x : ℕ) : ℕ :=
  let nb := minBits x
  let nb8 := nb / 8
  if nb % 8 = 0 then nb8 else nb8 + 1

def natToHexChar : ℕ → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | 15 => 'f'
  | _ => '*'

def natToBytesBe (n : ℕ) : List ℕ :=
  let q := n / 16
  let r := n % 16
  if q == 0 then [r]
  else natToBytesBe q ++ [r]
decreasing_by grind

def natToHex (n : ℕ) : String :=
  let s := String.ofList ((natToBytesBe n).map natToHexChar)
  if s.length % 2 = 0 then s else "0" ++ s

def natOfBytesBe (a : Array UInt8) : ℕ :=
  (a.reverse.foldl (fun (pow,acc) i => (pow*256, acc + (i.toNat * pow))) (1,0)).2

--#eval natToHex (natOfBytesBe #[0x61, 0x62, 0x63, 0x80])

end Clap

def Lean.Expr.foldlRecM {α : Type}
  {m : Type → Type} [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
  (f : α → Expr → m α) (init : α) (e : Expr) : m α :=
  (·.2) <$> (
    StateT.run (
      Meta.transform e <| fun e' ↦
        Functor.mapConst TransformStep.continue (get >>= monadLift ∘ flip f e' >>= set)
    ) init
  )

lemma ZMod.val_sum' {m n : ℕ} [NeZero n] {f : Fin m → ZMod n} :
    (∑ i, f i).val =  (∑ i, (f i).val) % n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ZMod.val_add, ih, Nat.add_mod_mod]

lemma ZMod.val_sum {n : ℕ} [NeZero n] {α : Type} [Fintype α] {f : α → ZMod n} :
    (∑ i, f i).val =  (∑ i, (f i).val) % n := by
  rcases Finite.exists_equiv_fin α with ⟨α_size, ⟨exists_bij⟩⟩
  let g := exists_bij.toFun
  let g_inv := exists_bij.invFun
  have h₁ {β : Type} [Semiring β] {f : α → β} : ∑ i, f i = ∑ i, f (g_inv i) := by
    refine Function.Bijective.finsetSum g (Equiv.bijective exists_bij) f (fun x => f (g_inv x)) ?_
    intros x
    congr
    dsimp [g, g_inv]
    exact (Equiv.apply_eq_iff_eq_symm_apply exists_bij).mp rfl
  rw [h₁, h₁]
  exact val_sum'

-- LSB decoding of a bignum limb list into `ℕ`, using base `2^w`
def limbsToNat {p : ℕ} (w : ℕ) : List (ZMod p) → ℕ
    | []      => 0
    | x :: xs => x.val + 2^w * limbsToNat w xs

/- LSB encoding of a `ℕ` into `k` limbs of `w` bits as `ZMod p`. The result always
   has length `k`; higher bits of `n` beyond `k·w` are truncated. -/
def natToLimbs {p : ℕ} (w : ℕ) : ℕ → ℕ → List (ZMod p)
    | 0,     _ => []
    | k + 1, n => ((n % 2^w : ℕ) : ZMod p) :: natToLimbs w k (n / 2^w)

@[simp, grind =]
lemma length_natToLimbs {p w k n : ℕ}:
  (natToLimbs (p := p) w k n).length =
  k
:= by
  induction k generalizing n <;> grind [natToLimbs]

def natToLimbsV (p : ℕ) (w : ℕ) (k : ℕ) (n : ℕ) : Vector (ZMod p) k :=
  ⟨⟨natToLimbs w k n⟩, length_natToLimbs⟩

/-- Every limb `natToLimbs` produces is `< 2^w`, unconditionally — no relationship between `w`
and `p` is needed: the underlying `Nat` digit is already `< 2^w` before the `ZMod p` cast, and a
cast's `.val` only ever shrinks a value (via `% p`), never grows it. -/
lemma natToLimbs_val_lt {p w k n : ℕ} :
  ∀ x ∈ natToLimbs (p := p) w k n, x.val < 2^w := by
  induction k generalizing n with
  | zero => simp [natToLimbs]
  | succ k ih =>
    simp only [natToLimbs, List.mem_cons]
    rintro x (rfl | hx)
    · calc (((n % 2^w : ℕ) : ZMod p)).val = (n % 2^w) % p := ZMod.val_natCast _ _
        _ ≤ n % 2^w := Nat.mod_le _ _
        _ < 2^w := Nat.mod_lt _ (by positivity)
    · exact ih x hx

lemma natToLimbsV_val_lt {p w k n : ℕ} :
  ∀ x ∈ (natToLimbsV p w k n).toList, x.val < 2^w := natToLimbs_val_lt

/-- A list of limbs each `< 2^w` decodes to something `< 2^(w · length)` — pure `ℕ` induction,
geometric bound, no `p`-dependence. -/
lemma limbsToNat_lt {p w : ℕ} :
  ∀ {l : List (ZMod p)}, (∀ x ∈ l, x.val < 2^w) → limbsToNat w l < 2^(w * l.length) := by
  intro l
  induction l with
  | nil => simp [limbsToNat]
  | cons x xs ih =>
    intro h
    have hx : x.val < 2^w := h x (by simp)
    have hxs : limbsToNat w xs < 2^(w * xs.length) := ih (fun y hy => h y (by simp [hy]))
    simp only [limbsToNat, List.length_cons]
    calc x.val + 2^w * limbsToNat w xs
        < 2^w + 2^w * limbsToNat w xs := by omega
      _ = 2^w * (limbsToNat w xs + 1) := by ring
      _ ≤ 2^w * 2^(w * xs.length) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 2^(w * (xs.length + 1)) := by rw [← pow_add]; ring_nf

/-- Decode-of-encode round trip, bounded: when `2^w ≤ p` (so no digit gets wrapped by the `ZMod
p` cast) and `n` already fits in `w·k` bits, `natToLimbsV` followed by `limbsToNat` is the
identity. This is the fact that lets consecutive `fpMul` applications compose through the
`FVec`/`Vector (ZMod p) 32` representation. -/
lemma limbsToNat_natToLimbs_of_lt {p w : ℕ} (h_w : 2^w ≤ p) :
  ∀ {k n : ℕ}, n < 2^(w * k) → limbsToNat (p := p) w (natToLimbs w k n) = n := by
  intro k
  induction k with
  | zero => intro n hn; simp [natToLimbs, limbsToNat] at hn ⊢; omega
  | succ k ih =>
    intro n hn
    simp only [natToLimbs, limbsToNat]
    have h_digit_lt : n % 2^w < 2^w := Nat.mod_lt _ (by positivity)
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le h_digit_lt h_w)]
    have hn' : n < 2^(w * k) * 2^w := by
      have hex : w * (k + 1) = w * k + w := by ring
      rw [hex, pow_add] at hn
      exact hn
    have hdiv : n / 2^w < 2^(w * k) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hn'
    rw [ih hdiv]
    exact Nat.mod_add_div n (2^w)

lemma limbsToNat_natToLimbsV_of_lt {p w k n : ℕ} (h_w : 2^w ≤ p) (h_n : n < 2^(w * k)) :
  limbsToNat (p := p) w (natToLimbsV p w k n).toList = n :=
  limbsToNat_natToLimbs_of_lt h_w h_n

def toChunks {w} {α:Type} (size : ℕ) (bits : Vector α (w*size)) : Vector (Vector α size) w :=
  step 0 (by omega) #v[]
where
  step (cnt:ℕ) (h:cnt<=w) (res : Vector (Vector α size) cnt) : Vector (Vector α size) w :=
    if h : cnt = w
    then
      h ▸ res
    else
      let word : Vector α size :=
        have h : (min ((cnt + 1) * size) (w * size) - cnt * size) = size := by
          grind [Nat.mul_le_mul_right]
        h ▸ bits.extract (cnt*size) ((cnt+1)*size)
      let res := res.push word
      step (cnt+1) (by omega) res

/-- The index `toChunks` reads for element `j` of chunk `i` is in range. -/
theorem toChunks_index_lt {w size i j : ℕ} (hi : i < w) (hj : j < size) :
    i * size + j < w * size := by
  have : i * size + j < (i + 1) * size := by rw [Nat.succ_mul]; omega
  have : (i + 1) * size ≤ w * size := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem Vector.getElem_eqRec_size {α} {n m : ℕ} (h : n = m) (v : Vector α n) (j : ℕ)
    (hj : j < m) : (h ▸ v)[j] = v[j]'(h ▸ hj) := by
  subst h; rfl

/-- The invariant of `toChunks.step`: the chunks already accumulated stay put, and every chunk it
appends is the matching `extract` of `bits`. -/
theorem toChunks_step_getElem {α} {w size} (bits : Vector α (w * size))
    (cnt : ℕ) (h : cnt ≤ w) (res : Vector (Vector α size) cnt)
    (hres : ∀ (i : ℕ) (hi : i < cnt) (j : ℕ) (hj : j < size),
      res[i][j] = bits[i * size + j]'(toChunks_index_lt (by omega) hj))
    (i : ℕ) (hi : i < w) (j : ℕ) (hj : j < size) :
    (toChunks.step size bits cnt h res)[i][j] = bits[i * size + j]'(toChunks_index_lt hi hj) := by
  induction cnt, h, res using toChunks.step.induct (size := size) (bits := bits) with
  | case1 h res =>
    rw [toChunks.step]; simp
    exact hres i hi j hj
  | case2 cnt h res hcnt word res' ih =>
    rw [toChunks.step]; simp [hcnt]
    apply ih
    intro i' hi' j' hj'
    simp only [res', Vector.getElem_push]
    split
    · exact hres i' (by omega) j' hj'
    · have : i' = cnt := by omega
      subst this
      simp only [word]
      rw [Vector.getElem_eqRec_size, Vector.getElem_extract]

/-- Element `j` of chunk `i` is element `i * size + j` of the input. -/
@[simp]
theorem getElem_toChunks {α} {w size} (bits : Vector α (w * size)) (i : ℕ) (hi : i < w)
    (j : ℕ) (hj : j < size) :
    (toChunks size bits)[i][j] = bits[i * size + j]'(toChunks_index_lt hi hj) :=
  toChunks_step_getElem bits 0 (by omega) #v[] (fun _ h => absurd h (by omega)) i hi j hj
