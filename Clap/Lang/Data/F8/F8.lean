import Clap.Lang.Core.F.lessThan
import Clap.Lang.Core.FB.eq
namespace Clap.Lang.F8

variable {p : ℕ}

def eq [p.AtLeastTwo] (a b : F p) : ClapM p (FB p) := Clap.Lang.eq a b

def lessThan (a b : F p) : ClapM p (FB p) := Clap.Lang.lessThan 8 a b

def greaterThan (a b : F p) : ClapM p (FB p) := Clap.Lang.greaterThan 8 a b

def lessEqThan (a b : F p) : ClapM p (FB p) := Clap.Lang.lessEqThan 8 a b

def greaterEqThan (a b : F p) : ClapM p (FB p) := Clap.Lang.greaterEqThan 8 a b

/-! ## Specifications

Each comparison has two. `convertsM` takes typed bytes — `F8.conversion` operands — and states
the comparison on `UInt8`. `convertsM_unchecked` takes `F.conversion` operands at arbitrary values,
as a character read from a top-level input is, and states what the circuit computes for them:
`lessThan.lessThanRaw` / `lessThan.lessThanOk` at `w = 8`. Use it for characters that are
range-checked in the circuit rather than typed, and rewrite its constraint under that range check
with `convertsM_bind_guard`. -/

/-- A byte's field value is its `toNat`, when the field is big enough to hold a byte. -/
lemma val_eq {e_val : UInt8} (hp : 2 ^ 8 < p) :
    ((e_val.toNat : ZMod p)).val = e_val.toNat := by
  have h_lt : e_val.toNat < 256 := e_val.toNat_lt_size
  have h_pow : (2 : ℕ) ^ 8 = 256 := by norm_num
  exact ZMod.val_natCast_of_lt (by omega)

/-- The `< 2^8` bound the comparison family needs of each operand. -/
lemma val_lt {e_val : UInt8} (hp : 2 ^ 8 < p) :
    ((e_val.toNat : ZMod p)).val < 2 ^ 8 := by
  have h_lt : e_val.toNat < 256 := e_val.toNat_lt_size
  rw [val_eq hp]
  norm_num
  omega

/-- A byte fits below `p` when a comparison's offset does. -/
private lemma byte_lt (hp : Clap.Lang.lessThan.OffsetFits p 8) : 2 ^ 8 < p :=
  lt_of_lt_of_le (by norm_num) hp

namespace lessThan

lemma convertsM_unchecked
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F p}
  {a_val b_val : ZMod p}
  (h_a : Converts F.conversion state a a_val)
  (h_b : Converts F.conversion state b b_val)
  (h_field : Clap.Lang.lessThan.OffsetFits p 8)
:
  ConvertsM FB.conversion (F8.lessThan a b) state
    (Clap.Lang.lessThan.lessThanRaw 8 a_val b_val) (Clap.Lang.lessThan.lessThanOk 8 a_val b_val)
:= Clap.Lang.lessThan.convertsM_unchecked (w := 8) h_a h_b h_field

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F8 p}
  {a_val b_val : UInt8}
  (hp : Clap.Lang.lessThan.OffsetFits p 8)
  (h_a : Converts F8.conversion state a a_val)
  (h_b : Converts F8.conversion state b b_val)
:
  ConvertsM FB.conversion (F8.lessThan a b) state (decide (a_val < b_val)) True
:= by
  unfold F8.lessThan
  apply convertsM_of_convertsM
    (Clap.Lang.lessThan.convertsM
      (F.converts_of_F8_converts h_a) (F.converts_of_F8_converts h_b)
      (val_lt (byte_lt hp)) (val_lt (byte_lt hp)) hp)
  · rw [val_eq (byte_lt hp), val_eq (byte_lt hp)]; rfl
  · trivial

end lessThan

namespace greaterThan

lemma convertsM_unchecked
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F p}
  {a_val b_val : ZMod p}
  (h_a : Converts F.conversion state a a_val)
  (h_b : Converts F.conversion state b b_val)
  (h_field : Clap.Lang.lessThan.OffsetFits p 8)
:
  ConvertsM FB.conversion (F8.greaterThan a b) state
    (Clap.Lang.lessThan.lessThanRaw 8 b_val a_val) (Clap.Lang.lessThan.lessThanOk 8 b_val a_val)
:= Clap.Lang.greaterThan.convertsM_unchecked (w := 8) h_a h_b h_field

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F8 p}
  {a_val b_val : UInt8}
  (hp : Clap.Lang.lessThan.OffsetFits p 8)
  (h_a : Converts F8.conversion state a a_val)
  (h_b : Converts F8.conversion state b b_val)
:
  ConvertsM FB.conversion (F8.greaterThan a b) state (decide (b_val < a_val)) True
:= by
  unfold F8.greaterThan
  apply convertsM_of_convertsM
    (Clap.Lang.greaterThan.convertsM
      (F.converts_of_F8_converts h_a) (F.converts_of_F8_converts h_b)
      (val_lt (byte_lt hp)) (val_lt (byte_lt hp)) hp)
  · rw [val_eq (byte_lt hp), val_eq (byte_lt hp)]; rfl
  · trivial

end greaterThan

namespace lessEqThan

lemma convertsM_unchecked
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F p}
  {a_val b_val : ZMod p}
  (h_a : Converts F.conversion state a a_val)
  (h_b : Converts F.conversion state b b_val)
  (h_field : Clap.Lang.lessThan.OffsetFits p 8)
:
  ConvertsM FB.conversion (F8.lessEqThan a b) state
    (!Clap.Lang.lessThan.lessThanRaw 8 b_val a_val) (Clap.Lang.lessThan.lessThanOk 8 b_val a_val)
:= Clap.Lang.lessEqThan.convertsM_unchecked (w := 8) h_a h_b h_field

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F8 p}
  {a_val b_val : UInt8}
  (hp : Clap.Lang.lessThan.OffsetFits p 8)
  (h_a : Converts F8.conversion state a a_val)
  (h_b : Converts F8.conversion state b b_val)
:
  ConvertsM FB.conversion (F8.lessEqThan a b) state (decide (a_val ≤ b_val)) True
:= by
  unfold F8.lessEqThan
  apply convertsM_of_convertsM
    (Clap.Lang.lessEqThan.convertsM
      (F.converts_of_F8_converts h_a) (F.converts_of_F8_converts h_b)
      (val_lt (byte_lt hp)) (val_lt (byte_lt hp)) hp)
  · rw [val_eq (byte_lt hp), val_eq (byte_lt hp)]; rfl
  · trivial

end lessEqThan

namespace greaterEqThan

lemma convertsM_unchecked
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F p}
  {a_val b_val : ZMod p}
  (h_a : Converts F.conversion state a a_val)
  (h_b : Converts F.conversion state b b_val)
  (h_field : Clap.Lang.lessThan.OffsetFits p 8)
:
  ConvertsM FB.conversion (F8.greaterEqThan a b) state
    (!Clap.Lang.lessThan.lessThanRaw 8 a_val b_val) (Clap.Lang.lessThan.lessThanOk 8 a_val b_val)
:= Clap.Lang.greaterEqThan.convertsM_unchecked (w := 8) h_a h_b h_field

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F8 p}
  {a_val b_val : UInt8}
  (hp : Clap.Lang.lessThan.OffsetFits p 8)
  (h_a : Converts F8.conversion state a a_val)
  (h_b : Converts F8.conversion state b b_val)
:
  ConvertsM FB.conversion (F8.greaterEqThan a b) state (decide (b_val ≤ a_val)) True
:= by
  unfold F8.greaterEqThan
  apply convertsM_of_convertsM
    (Clap.Lang.greaterEqThan.convertsM
      (F.converts_of_F8_converts h_a) (F.converts_of_F8_converts h_b)
      (val_lt (byte_lt hp)) (val_lt (byte_lt hp)) hp)
  · rw [val_eq (byte_lt hp), val_eq (byte_lt hp)]; rfl
  · trivial

end greaterEqThan

namespace eq

lemma convertsM
  [p.AtLeastTwo]
  {state : ClapMState p}
  {a b : F8 p}
  {a_val b_val : UInt8}
  (hp : 2 ^ (8 + 1) < p)
  (h_a : Converts F8.conversion state a a_val)
  (h_b : Converts F8.conversion state b b_val)
:
  ConvertsM FB.conversion (F8.eq a b) state (decide (a_val = b_val)) True
:= by
  unfold F8.eq
  apply convertsM_of_convertsM
    (Clap.Lang.eq.convertsM (F.converts_of_F8_converts h_a) (F.converts_of_F8_converts h_b))
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [← (ZMod.val_injective p).eq_iff, val_eq (lt_trans (by norm_num) hp),
      val_eq (lt_trans (by norm_num) hp), ← UInt8.toNat_inj]
  · trivial

end eq

end Clap.Lang.F8
