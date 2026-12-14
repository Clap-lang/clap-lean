import Clap.Keyless.Input

open Clap Lang FString FArray Primes

variable {p : ℕ} [Fact (Nat.Prime p)]

def fpMul (width : ℕ) (a b modulus : FVec p 32) :
  ClapM p (FVec p 32)
:= sorry

/-- `n + 1` repeated squarings mod `modulus`, starting from `base`: `fpSquareN w n base modulus`
is `base` squared `n + 1` times — one initial `fpMul` of `base` against itself, then `n` more
`fpMul`s of the running result against itself. Indexed so that `fpSquareN w n` is *always* the
output of at least one real `fpMul` call (never the untouched, unreduced `base`) — this is what
lets the closed-form spec `Base ^ (2 ^ (n+1)) % Mod` hold at every `n`, including `n = 0`, with
no "`base` already reduced mod `modulus`" side condition. -/
def fpSquareN (w : ℕ) (n : ℕ) (base modulus : FVec p 32) : ClapM p (FVec p 32) :=
  match n with
  | 0     => fpMul w base base modulus
  | n + 1 => do
      let prev ← fpSquareN w n base modulus
      fpMul w prev prev modulus

omit [Fact (Nat.Prime p)] in
@[simp, grind =]
lemma fpSquareN_zero {w : ℕ} {base modulus : FVec p 32} :
  fpSquareN w 0 base modulus = fpMul w base base modulus := rfl

omit [Fact (Nat.Prime p)] in
@[simp, grind =]
lemma fpSquareN_succ {w n : ℕ} {base modulus : FVec p 32} :
  fpSquareN w (n + 1) base modulus = (do
    let prev ← fpSquareN w n base modulus
    fpMul w prev prev modulus) := rfl

/--
`base^65537 mod modulus` on bignum operands.

Since `65537 = 2^16 + 1`, we compute `base^(2^16) · base` by unrolling 16 squarings (`fpMul` of a value by itself) and one final multiplication by `base`. 16 squarings is `fpSquareN w 15`
(`fpSquareN` counts "squarings minus one" — see its docstring).
`w` = bit-width per limb, `k` = number of limbs, limbs are LSB-first in `ZMod p`, matching `fpMul`
-/
def fpPow65537Mod (w : ℕ)
  (base modulus : FVec p 32) :
  ClapM p (FVec p 32)
:= do
  let d16 ← fpSquareN w 15 base modulus
  fpMul w d16 base modulus

namespace fpMul

/-- Inspired from `fpMul` from old/Clap/Spec.lean;
Will probably have to be fixed once we have the fpMul circuit.
-/
def fpMulSpec (width : ℕ) (a b modulus_val : Vector (ZMod p) 32) :
  Vector (ZMod p) 32
:=
  let A : Nat := limbsToNat width a.toList
  let B : Nat := limbsToNat width b.toList
  let C : Nat := limbsToNat width modulus_val.toList
  -- if C = 0 then none
  natToLimbsV p width 32 ((A * B) % C)

/-- Inspired from `fpMul` from old/Clap/Spec.lean;
Will probably have to be fixed once we have the fpMul circuit.
-/
lemma convertsM
  {state}
  {width : ℕ}
  {a b modulus : FVec p 32}
  {a_val b_val modulus_val : Vector (ZMod p) 32}
  (h_a : Converts FVec.conversion state a a_val)
  (h_b : Converts FVec.conversion state b b_val)
  (h_mod : Converts FVec.conversion state modulus modulus_val)
  :
  ConvertsM FVec.conversion
    (fpMul width a b modulus)
    state
    (fpMulSpec width a_val b_val modulus_val)
    ( (∀ x ∈ a_val, x.val < 2^width) ∧
      (∀ x ∈ b_val, x.val < 2^width) ∧
      (∀ x ∈ modulus_val, x.val < 2^width) ∧
      limbsToNat width modulus_val.toList ≠ 0
    )
:= sorry

end fpMul

namespace fpSquareN

/-- `base` squared `n + 1` times mod `modulus`, as a closed form on the underlying naturals. -/
def fpSquareNSpec (width : ℕ) (n : ℕ) (base_val modulus_val : Vector (ZMod p) 32) :
  Vector (ZMod p) 32
:=
  let Base : Nat := limbsToNat width base_val.toList
  let Mod : Nat := limbsToNat width modulus_val.toList
  natToLimbsV p width 32 (Base ^ (2 ^ (n + 1)) % Mod)

/-- `base_val`/`modulus_val`'s own limb ranges and the modulus-nonzero condition must be
hypotheses here, not part of the constraint slot: chaining `fpMul` calls re-decodes the previous
step's output via `limbsToNat`, and that decode only recovers the intended number when the
modulus is itself `< 2^(width·32)` — i.e. exactly `h_mod_range` below. Without it as an ambient
hypothesis, the claimed *value* (not just the constraint) would be false for an out-of-range
modulus: e.g. at `width = 1`, `p = 11`, `base_val = [2]`, `modulus_val = [5]` (`5 ≥ 2^1`), the real
circuit computes `[0]` after two squarings (`2² = 4 ≡ 4 (mod 5)`, truncated to 1 bit on encoding
→ `0`; then `0² ≡ 0`), while the naive closed form claims `2^4 % 5 = 1 ≠ 0`. With the ranges as
hypotheses, every per-step `fpMul` assertion is dischargeable from them, so the constraint slot
collapses to `True`. -/
lemma convertsM
  {state}
  {width n : ℕ}
  {base modulus : FVec p 32}
  {base_val modulus_val : Vector (ZMod p) 32}
  (h_w : 2 ^ width ≤ p)
  (h_base : Converts FVec.conversion state base base_val)
  (h_mod : Converts FVec.conversion state modulus modulus_val)
  (h_base_range : ∀ x ∈ base_val, x.val < 2^width)
  (h_mod_range : ∀ x ∈ modulus_val, x.val < 2^width)
  (h_mod_nz : limbsToNat width modulus_val.toList ≠ 0)
  :
  ConvertsM FVec.conversion
    (fpSquareN width n base modulus)
    state
    (fpSquareNSpec width n base_val modulus_val)
    True
:= by
  have h_mod_range' : ∀ x ∈ modulus_val.toList, x.val < 2^width :=
    fun x hx => h_mod_range x (by simpa using hx)
  have h_mod_bound : limbsToNat width modulus_val.toList < 2^(width*32) := by
    have := limbsToNat_lt (w := width) h_mod_range'
    simpa using this
  induction n with
  | zero =>
    rw [fpSquareN_zero]
    apply convertsM_of_convertsM (fpMul.convertsM h_base h_base h_mod)
    · simp only [fpMul.fpMulSpec, fpSquareNSpec]
      congr 1
      norm_num [sq]
    · exact iff_true_intro ⟨h_base_range, h_base_range, h_mod_range, h_mod_nz⟩
  | succ n ih =>
    rw [fpSquareN_succ]
    have h_mod' := converts_skip ih h_mod
    have h_mul := fpMul.convertsM (width := width) ih.result ih.result h_mod'
    have h_comb := convertsM_bind_and (function := fun prev => fpMul width prev prev modulus) ih h_mul
    apply convertsM_of_convertsM h_comb
    · have hM_lt :
        limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList
          < 2^(width*32) := by
        have h1 :
          limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList
            < limbsToNat width modulus_val.toList :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero h_mod_nz)
        exact lt_trans h1 h_mod_bound
      have hV : limbsToNat width (fpSquareNSpec width n base_val modulus_val).toList
          = limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList := by
        unfold fpSquareNSpec
        exact limbsToNat_natToLimbsV_of_lt h_w hM_lt
      have hexp : (2:ℕ)^(n+1) * 2 = 2^(n+1+1) := (pow_succ 2 (n+1)).symm
      have hval_eq :
        limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList *
          (limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList) %
          limbsToNat width modulus_val.toList
        = limbsToNat width base_val.toList ^ (2^(n+1+1)) % limbsToNat width modulus_val.toList := by
        calc
          limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList *
              (limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList) %
              limbsToNat width modulus_val.toList
              = (limbsToNat width base_val.toList ^ (2^(n+1)) % limbsToNat width modulus_val.toList) ^ 2 %
                  limbsToNat width modulus_val.toList := by rw [← pow_two]
            _ = (limbsToNat width base_val.toList ^ (2^(n+1))) ^ 2 %
                  limbsToNat width modulus_val.toList := by rw [← Nat.pow_mod]
            _ = limbsToNat width base_val.toList ^ (2^(n+1) * 2) %
                  limbsToNat width modulus_val.toList := by rw [← pow_mul]
            _ = limbsToNat width base_val.toList ^ (2^(n+1+1)) %
                  limbsToNat width modulus_val.toList := by rw [hexp]
      simp only [fpMul.fpMulSpec]
      rw [hV, hval_eq]
      rfl
    · refine iff_true_intro ⟨trivial, ?_, ?_, h_mod_range, h_mod_nz⟩ <;>
        (simp only [fpSquareNSpec]
         exact fun x hx => natToLimbsV_val_lt x (by simpa using hx))

end fpSquareN

namespace fpPow65537Mod

def fpPow65537ModSpec (width : ℕ) (base_val modulus_val : Vector (ZMod p) 32) :
  Vector (ZMod p) 32
:=
  let Base : Nat := limbsToNat width base_val.toList
  let Mod : Nat := limbsToNat width modulus_val.toList
  natToLimbsV p width 32 (Base^65537 % Mod)

lemma convertsM
  {state}
  {width : ℕ}
  {base modulus : FVec p 32}
  {base_val modulus_val : Vector (ZMod p) 32}
  (h_w : 2 ^ width ≤ p)
  (h_base : Converts FVec.conversion state base base_val)
  (h_mod : Converts FVec.conversion state modulus modulus_val)
  (h_base_range : ∀ x ∈ base_val, x.val < 2^width)
  (h_mod_range : ∀ x ∈ modulus_val, x.val < 2^width)
  (h_mod_nz : limbsToNat width modulus_val.toList ≠ 0)
  :
  ConvertsM FVec.conversion
    (fpPow65537Mod width base modulus)
    state
    (fpPow65537ModSpec width base_val modulus_val)
    True
:= by
  have h_mod_range' : ∀ x ∈ modulus_val.toList, x.val < 2^width :=
    fun x hx => h_mod_range x (by simpa using hx)
  have h_mod_bound : limbsToNat width modulus_val.toList < 2^(width*32) := by
    have := limbsToNat_lt (w := width) h_mod_range'
    simpa using this
  have h15 := fpSquareN.convertsM (n := 15) h_w h_base h_mod h_base_range h_mod_range h_mod_nz
  have h_base' := converts_skip h15 h_base
  have h_mod' := converts_skip h15 h_mod
  have h_mul := fpMul.convertsM (width := width) h15.result h_base' h_mod'
  have h_comb := convertsM_bind_and (function := fun d16 => fpMul width d16 base modulus) h15 h_mul
  unfold fpPow65537Mod
  apply convertsM_of_convertsM h_comb
  · have hM_lt :
      limbsToNat width base_val.toList ^ (2^16) % limbsToNat width modulus_val.toList
        < 2^(width*32) := by
      have h1 :
        limbsToNat width base_val.toList ^ (2^16) % limbsToNat width modulus_val.toList
          < limbsToNat width modulus_val.toList :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero h_mod_nz)
      exact lt_trans h1 h_mod_bound
    have hV : limbsToNat width (fpSquareN.fpSquareNSpec width 15 base_val modulus_val).toList
        = limbsToNat width base_val.toList ^ (2^16) % limbsToNat width modulus_val.toList := by
      unfold fpSquareN.fpSquareNSpec
      exact limbsToNat_natToLimbsV_of_lt h_w hM_lt
    have hval_eq :
      limbsToNat width base_val.toList ^ (2^16) % limbsToNat width modulus_val.toList *
        limbsToNat width base_val.toList % limbsToNat width modulus_val.toList
      = limbsToNat width base_val.toList ^ 65537 % limbsToNat width modulus_val.toList := by
      have hmeq :
        limbsToNat width base_val.toList ^ (2^16) % limbsToNat width modulus_val.toList *
          limbsToNat width base_val.toList % limbsToNat width modulus_val.toList =
        limbsToNat width base_val.toList ^ (2^16) * limbsToNat width base_val.toList %
          limbsToNat width modulus_val.toList :=
        (Nat.mod_modEq _ _).mul_right _
      rw [hmeq, ← pow_succ]
      norm_num
    simp only [fpMul.fpMulSpec]
    rw [hV, hval_eq]
    rfl
  · refine iff_true_intro ⟨trivial, ?_, h_base_range, h_mod_range, h_mod_nz⟩
    simp only [fpSquareN.fpSquareNSpec]
    exact fun x hx => natToLimbsV_val_lt x (by simpa using hx)

end fpPow65537Mod
