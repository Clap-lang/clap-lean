import Clap.Compiler.Opt.Pass

/-!
# Rows

Linear forms in canonical order, and the linear form and wires of a row.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Strictly increasing wires and no zero coefficient. -/
def isCanonical : Coefficients p → Bool
  | [] => true
  | [(_, c)] => c.val != 0
  | (i, c) :: rest@((j, _) :: _) => c.val != 0 && i < j && isCanonical rest

/-- Terms sorted by key, with the terms of each key summed and zero terms dropped. -/
@[inline] def sumSorted {κ : Type} [BEq κ] (a : List (κ × ZMod p)) : List (κ × ZMod p) :=
  let _ : Add (ZMod p) := inferInstance
  let summed := a.foldl (init := []) fun acc (i, c) ↦
    match acc with
    | (j, d) :: rest => if i == j then (j, d + c) :: rest else (i, c) :: acc
    | [] => [(i, c)]
  (summed.filter (·.2.val != 0)).reverse

/-- `a` sorted by wire, with the terms of each wire summed and zero terms dropped. -/
def canonical (a : Coefficients p) : Coefficients p :=
  if isCanonical a then a else sumSorted (a.mergeSort fun x y ↦ x.1 ≤ y.1)

/-- The constant of a form that has no other wire. -/
def constantOf? (a : Coefficients p) : Option (ZMod p) :=
  match a with
  | [] => some 0
  | [(0, k)] => some k
  | _ => none

/-- Whether a form is the constant 0. -/
def isZeroForm (a : Coefficients p) : Bool :=
  match a with
  | [] => true
  | [(0, k)] => k.val == 0
  | _ => false

/-- `a` times `k`, without zero terms. -/
def scaled (k : ZMod p) (a : Coefficients p) : Coefficients p :=
  let _ : Mul (ZMod p) := inferInstance
  (a.map fun (i, c) ↦ (i, k * c)).filter (·.2.val != 0)

/-- `-a`, without zero terms. -/
def negated (a : Coefficients p) : Coefficients p :=
  let _ : Neg (ZMod p) := inferInstance
  (a.map fun (i, c) ↦ (i, -c)).filter (·.2.val != 0)

/-- `x * y` as a linear form, when `x` or `y` is constant. -/
def mulLinear? (x y : Coefficients p) : Option (Coefficients p) :=
  match constantOf? x, constantOf? y with
  | some k, _ => some (scaled k y)
  | none, some k => some (scaled k x)
  | none, none => none

/-- The terms of `A * B - C`, when `A` or `B` is constant. -/
def linearForm? (A B C : Coefficients p) : Option (Coefficients p) :=
  (mulLinear? A B).map (· ++ negated C)

/-- `c⁻¹`, without inverting `1` or `-1`. -/
def inv (c : ZMod p) : ZMod p :=
  if c.val == 1 || c.val + 1 == p then c else c⁻¹

/-- `a` scaled so its first coefficient is 1, and the scale. -/
def monic {κ : Type} (a : List (κ × ZMod p)) : List (κ × ZMod p) × ZMod p :=
  match a with
  | [] => ([], 1)
  | (_, c) :: _ =>
    let k := inv c
    if k.val == 1 then (a, k) else
    let _ : Mul (ZMod p) := inferInstance
    (a.map fun (m, d) ↦ (m, k * d), k)

/-- The wires of `q`, once each, by stamping them in `mark`. -/
def wiresOf (mark : Array ℕ) (stamp : ℕ) (q : NormalQuadratic p) : List ℕ × Array ℕ :=
  let add (acc : List ℕ × Array ℕ) (a : Coefficients p) := a.foldl (init := acc)
    fun (ws, mark) (i, _) ↦
      if mark[i]?.getD 0 == stamp then (ws, mark) else (i :: ws, mark.setIfInBounds i stamp)
  add (add (add ([], mark) q.A) q.B) q.C

/-- The coefficients as numbers. -/
def key (a : Coefficients p) : List (ℕ × ℕ) :=
  a.map fun (i, c) ↦ (i, c.val)

end Clap.Opt
