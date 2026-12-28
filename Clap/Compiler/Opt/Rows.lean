import Clap.Compiler.toR1CS

/-!
# Rows

Rows and their origin, linear forms in canonical order, and the linear form and wires of a row.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ}

/-- Rows over wire 0 (ONE), the inputs at wires `1` to `numInputs`, then the other wires. -/
structure Rows (p : ℕ) where
  numWires : ℕ
  numInputs : ℕ
  rows : Array (NormalQuadratic p)

/-- Where the rows and wires of a rows pass's output come from. -/
structure RowsOrigin where
  /-- the input row behind each output row -/
  row : ℕ → ℕ
  /-- the input wire behind each output wire -/
  wire : ℕ → ℕ

namespace RowsOrigin

def id : RowsOrigin := ⟨fun r ↦ r, fun w ↦ w⟩

/-- `first`, then `second`, back to the input of `first`. -/
def andThen (first second : RowsOrigin) : RowsOrigin := ⟨first.row ∘ second.row, first.wire ∘ second.wire⟩

end RowsOrigin

/-- The rows at the increasing indices `kept`, and the input row behind each. -/
def Rows.select (rows : Rows p) (kept : Array ℕ) : Rows p × RowsOrigin :=
  ({ rows with rows := foldIdx kept (.emptyWithCapacity kept.size) fun out j _ ↦
      match rows.rows[j]? with
      | some q => out.push q
      | none => out },
    ⟨fun j ↦ kept[j]?.getD j, fun w ↦ w⟩)

variable [Fact (Nat.Prime p)]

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

/-- The wire-0 constant and remaining terms of a canonical form. -/
def splitConst : Coefficients p → ZMod p × Coefficients p
  | (0, k) :: rest => (k, rest)
  | a => (0, a)

/-- Canonical right-hand side `C - a₀ * Bh - b₀ * Ah - a₀ * b₀` of `(a₀ + Ah) * (b₀ + Bh) = C`. -/
def quadRHS (a₀ : ZMod p) (Ah : Coefficients p) (b₀ : ZMod p) (Bh C : Coefficients p) :
    Coefficients p :=
  if a₀.val == 0 && b₀.val == 0 then canonical C else
  let _ : Mul (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  let tA := if b₀.val == 0 then [] else scaled (-b₀) Ah
  let tB := if a₀.val == 0 then [] else scaled (-a₀) Bh
  let c₀ := -(a₀ * b₀)
  let t₀ := if c₀.val == 0 then [] else [(0, c₀)]
  canonical (t₀ ++ C ++ tB ++ tA)

end Clap.Opt
