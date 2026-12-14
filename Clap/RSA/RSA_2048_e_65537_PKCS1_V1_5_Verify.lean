import Clap.Lang.Core.F.mkF
import Clap.Lang.Core.FUnit.assert_eq
import Clap.RSA.fpPow65537Mod

open Clap Lang

variable {p : ℕ} [Fact (Nat.Prime p)]

instance : p.AtLeastTwo := ⟨Nat.Prime.two_le Fact.out⟩

/-- Bridges a plain `FVec.converts_getElem` fact to the bang-indexed circuit term `v[idx]!`
used uniformly in `RSA_2048_e_65537_PKCS1_V1_5_Verify`'s body, keeping the ideal value plain
(`v_val[idx]`) to match the target statement's indexing at literal positions. -/
private lemma getElemBang_of_converts
  {k : ℕ} {state : ClapMState p} {v : FVec p k} {v_val : Vector (ZMod p) k}
  (h : Converts FVec.conversion state v v_val) (idx : ℕ) (h_idx : idx < k) :
  Converts F.conversion state v[idx]! v_val[idx]
:= by
  simp only [getElem!_pos v idx h_idx]
  exact FVec.converts_getElem h h_idx

/-- As `getElemBang_of_converts`, but also bangs the ideal value — for a non-literal index
such as `assertRangeEqConst`'s `start + i`, where the target statement itself stays
bang-indexed. -/
private lemma getElemBangBang_of_converts
  {k : ℕ} {state : ClapMState p} {v : FVec p k} {v_val : Vector (ZMod p) k}
  (h : Converts FVec.conversion state v v_val) (idx : ℕ) (h_idx : idx < k) :
  Converts F.conversion state v[idx]! v_val[idx]!
:= by
  simp only [getElem!_pos v idx h_idx, getElem!_pos v_val idx h_idx]
  exact FVec.converts_getElem h h_idx

/-- `convertsM_bind_and`, specialised to a `Unit`-returning first action whose continuation does
not depend on its value. Unlike `convertsM_bind_and`, whose second hypothesis's action is stated
as `function (action.getResult …)` — a metavariable applied to a term, needing higher-order
unification to solve for `function` — here `A2` is a plain (non-applied) implicit, so Lean
assigns it directly from `h2`'s concrete type with no higher-order guessing. This is what makes
combining many already-built `ConvertsM` facts one pair at a time (rather than in one
deeply-nested term) actually elaborate quickly. -/
private lemma combine2
  {state1 : ClapMState p} {A1 A2 : ClapM p Unit} {P1 P2 : Prop}
  (h1 : ConvertsM FUnit.conversion A1 state1 () P1)
  (h2 : ConvertsM FUnit.conversion A2 (A1.getState state1) () P2) :
  ConvertsM FUnit.conversion (A1 >>= fun _ => A2) state1 () (P1 ∧ P2)
:= convertsM_bind_and h1 h2

/-- `ConvertsM` for a `let r ← mkF c; assert_eq pm[idx]! r` sub-block — the shape every
constant-limb assertion in `RSA_2048_e_65537_PKCS1_V1_5_Verify` unrolls to. Taking `state` as an
explicit argument (rather than leaving it to be inferred from context at the call site) is what
lets `mkF.convertsM`'s state be pinned by ordinary unification against `h_pm` when this lemma is
applied. -/
private lemma assertEqConstBang
  {state : ClapMState p} {pm : FVec p 32} {pm_val : Vector (ZMod p) 32}
  (h_pm : Converts FVec.conversion state pm pm_val) (idx : ℕ) (h_idx : idx < 32) (c : ZMod p) :
  ConvertsM FUnit.conversion (mkF c >>= fun r => assert_eq pm[idx]! r) state ()
    (pm_val[idx] = c)
:= by
  have h_one := mkF.convertsM (p := p) (a := c) (state := state)
  have h_pm' := converts_skip h_one h_pm
  have h_idx' := getElemBang_of_converts h_pm' idx h_idx
  apply convertsM_of_convertsM (convertsM_bind_and h_one (assert_eq.convertsM h_idx' h_one.result))
  · rfl
  · simp

/-- `assertRangeEqConst pm start n c` asserts `pm[start]! = c`, `pm[start+1]! = c`, …,
`pm[start+n]! = c` — the `n+1` identical equality assertions a
`for i in List.range' start (n+1) do assert_eq pm[i]! (←mkF c)` loop unrolls to. Indexed as
"count minus one", matching `fpSquareN`, so induction has a genuine base case at `n = 0` rather
than an empty range. -/
def assertRangeEqConst (pm : FVec p 32) (start n : ℕ) (c : ZMod p) : ClapM p Unit :=
  match n with
  | 0     => do assert_eq pm[start]! (←mkF c)
  | n + 1 => do
      assertRangeEqConst pm start n c
      assert_eq pm[start + (n + 1)]! (←mkF c)

omit [Fact (Nat.Prime p)] in
@[simp, grind =]
lemma assertRangeEqConst_zero {pm : FVec p 32} {start : ℕ} {c : ZMod p} :
  assertRangeEqConst pm start 0 c = (do assert_eq pm[start]! (←mkF c)) := rfl

omit [Fact (Nat.Prime p)] in
@[simp, grind =]
lemma assertRangeEqConst_succ {pm : FVec p 32} {start n : ℕ} {c : ZMod p} :
  assertRangeEqConst pm start (n + 1) c = (do
    assertRangeEqConst pm start n c
    assert_eq pm[start + (n + 1)]! (←mkF c)) := rfl

namespace assertRangeEqConst

lemma convertsM
  {state : ClapMState p} {pm : FVec p 32} {pm_val : Vector (ZMod p) 32}
  {start n : ℕ} {c : ZMod p}
  (h_pm : Converts FVec.conversion state pm pm_val)
  (h_range : start + n < 32)
  :
  ConvertsM FUnit.conversion (assertRangeEqConst pm start n c) state ()
    (∀ i ≤ n, pm_val[start + i]! = c)
:= by
  revert h_range
  induction n with
  | zero =>
    intro h_range
    rw [assertRangeEqConst_zero]
    have h_one := mkF.convertsM (p := p) (a := c) (state := state)
    have h_pm' := converts_skip h_one h_pm
    have h_idx := getElemBangBang_of_converts h_pm' start (by omega)
    apply convertsM_of_convertsM (convertsM_bind_and h_one (assert_eq.convertsM h_idx h_one.result))
    · rfl
    · simp
  | succ n ih =>
    intro h_range
    rw [assertRangeEqConst_succ]
    have h_ih := ih (by omega)
    have h_pm' := converts_skip h_ih h_pm
    have h_one := mkF.convertsM (p := p) (a := c)
      (state := (assertRangeEqConst pm start n c).getState state)
    have h_pm'' := converts_skip h_one h_pm'
    have h_idx := getElemBangBang_of_converts h_pm'' (start + (n + 1)) (by omega)
    apply convertsM_of_convertsM
      (convertsM_bind_and h_ih (convertsM_bind_and h_one (assert_eq.convertsM h_idx h_one.result)))
    · rfl
    · constructor
      · rintro ⟨h_prev, -, h_last⟩ i h_i
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · exact h_prev i (by omega)
        · have h_eq : i = n + 1 := by omega
          rw [h_eq]; exact h_last
      · intro h
        exact ⟨fun i h_i => h i (by omega), trivial, h (n + 1) (by omega)⟩

end assertRangeEqConst

def RSA_2048_e_65537_PKCS1_V1_5_Verify
  (sha2_hash : Vector (F p) 4)
  (signature : Vector (F p) 32)
  (pubkey_modulus : Vector (F p) 32)
  : ClapM p Unit
:= do
  -- "Decrypt" the signature: pm = signature^65537 mod modulus, as 32 × 64-bit limbs.
  let pm ← fpPow65537Mod 64 signature pubkey_modulus
  assert_eq pm[0]! sha2_hash[0]
  assert_eq pm[1]! sha2_hash[1]
  assert_eq pm[2]! sha2_hash[2]
  assert_eq pm[3]! sha2_hash[3]
  assert_eq pm[4]! (←mkF 217300885422736416)
  assert_eq pm[5]! (←mkF 938447882527703397)
  assert_eq pm[6]! (←mkF 0xFFFFFFFF00303130)
  assertRangeEqConst pm 7 23 18446744073709551615
  assert_eq pm[31]! (←mkF 562949953421311)

namespace RSA_2048_e_65537_PKCS1_V1_5_Verify

set_option maxHeartbeats 800000 in
lemma convertsM
  {state}
  {sha2_hash : FVec p 4}
  {signature pubkey_modulus : FVec p 32}
  {sha2_hash_val : Vector (ZMod p) 4}
  {signature_val pubkey_modulus_val : Vector (ZMod p) 32}
  (h_w : 2 ^ 64 ≤ p)
  (h_sha2_hash : Converts FVec.conversion state sha2_hash sha2_hash_val)
  (h_sig : Converts FVec.conversion state signature signature_val)
  (h_pm : Converts FVec.conversion state pubkey_modulus pubkey_modulus_val)
  (h_sig_range : ∀ x ∈ signature_val, x.val < 2 ^ 64)
  (h_mod_range : ∀ x ∈ pubkey_modulus_val, x.val < 2 ^ 64)
  (h_mod_nz : limbsToNat 64 pubkey_modulus_val.toList ≠ 0)
  :
  ConvertsM FUnit.conversion
    (RSA_2048_e_65537_PKCS1_V1_5_Verify sha2_hash signature pubkey_modulus)
    state
    ()
    ( let pm := fpPow65537Mod.fpPow65537ModSpec 64 signature_val pubkey_modulus_val
      pm[0] = sha2_hash_val[0] ∧
      pm[1] = sha2_hash_val[1] ∧
      pm[2] = sha2_hash_val[2] ∧
      pm[3] = sha2_hash_val[3] ∧
      pm[4] = (217300885422736416 : ZMod p) ∧
      pm[5] = (938447882527703397 : ZMod p) ∧
      pm[6] = (0xFFFFFFFF00303130 : ZMod p) ∧
      (∀ i ≤ 23, pm[7 + i]! = (18446744073709551615 : ZMod p)) ∧
      pm[31] = (562949953421311 : ZMod p)
    )
:= by
  unfold RSA_2048_e_65537_PKCS1_V1_5_Verify
  step fpPow65537Mod.convertsM h_w h_sig h_pm h_sig_range h_mod_range h_mod_nz as dec
  generalize hAct1 : assert_eq dec_result[0]! sha2_hash[0] = Act1
  generalize hAct2 : assert_eq dec_result[1]! sha2_hash[1] = Act2
  generalize hAct3 : assert_eq dec_result[2]! sha2_hash[2] = Act3
  generalize hAct4 : assert_eq dec_result[3]! sha2_hash[3] = Act4
  generalize hA8 : assertRangeEqConst dec_result 7 23 (18446744073709551615 : ZMod p) = A8
  generalize hAct9 : (mkF (562949953421311 : ZMod p) >>= fun r => assert_eq dec_result[31]! r) = Act9

  have hpm := h_dec
  have hsha := h_sha2_hash

  -- pm[0] = sha2_hash[0]
  have h1 := assert_eq.convertsM
    (getElemBang_of_converts hpm 0 (by norm_num))
    (FVec.converts_getElem hsha (i := 0) (by norm_num))
  rw [hAct1] at h1

  -- pm[1] = sha2_hash[1]
  replace hpm := converts_skip h1 hpm
  replace hsha := converts_skip h1 hsha
  have h2 := assert_eq.convertsM
    (getElemBang_of_converts hpm 1 (by norm_num))
    (FVec.converts_getElem hsha (i := 1) (by norm_num))
  rw [hAct2] at h2

  -- pm[2] = sha2_hash[2]
  replace hpm := converts_skip h2 hpm
  replace hsha := converts_skip h2 hsha
  have h3 := assert_eq.convertsM
    (getElemBang_of_converts hpm 2 (by norm_num))
    (FVec.converts_getElem hsha (i := 2) (by norm_num))
  rw [hAct3] at h3

  -- pm[3] = sha2_hash[3]
  replace hpm := converts_skip h3 hpm
  replace hsha := converts_skip h3 hsha
  have h4 := assert_eq.convertsM
    (getElemBang_of_converts hpm 3 (by norm_num))
    (FVec.converts_getElem hsha (i := 3) (by norm_num))
  rw [hAct4] at h4

  -- pm[4] = 217300885422736416
  replace hpm := converts_skip h4 hpm
  have h5 := assertEqConstBang hpm 4 (by norm_num) (217300885422736416 : ZMod p)

  -- pm[5] = 938447882527703397
  replace hpm := converts_skip h5 hpm
  have h6 := assertEqConstBang hpm 5 (by norm_num) (938447882527703397 : ZMod p)

  -- pm[6] = 0xFFFFFFFF00303130
  replace hpm := converts_skip h6 hpm
  have h7 := assertEqConstBang hpm 6 (by norm_num) (0xFFFFFFFF00303130 : ZMod p)

  -- assertRangeEqConst pm 7 23 18446744073709551615
  replace hpm := converts_skip h7 hpm
  have h8 := assertRangeEqConst.convertsM (start := 7) (n := 23)
    (c := (18446744073709551615 : ZMod p)) hpm (by norm_num)
  rw [hA8] at h8

  -- pm[31] = 562949953421311
  replace hpm := converts_skip h8 hpm
  have h9 := assertEqConstBang hpm 31 (by norm_num) (562949953421311 : ZMod p)
  rw [hAct9] at h9

  have hc89 := combine2 h8 h9
  have hc789 := combine2 h7 hc89
  have hc6789 := combine2 h6 hc789
  have hc56789 := combine2 h5 hc6789
  have hc456789 := combine2 h4 hc56789
  have hc3456789 := combine2 h3 hc456789
  have hc23456789 := combine2 h2 hc3456789
  have hcAll := combine2 h1 hc23456789
  simp only [bind_assoc] at hcAll

  apply convertsM_of_convertsM hcAll
  · rfl
  · tauto

end RSA_2048_e_65537_PKCS1_V1_5_Verify
