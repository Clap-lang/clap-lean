import Clap.Compiler.Opt.Rows

/-!
# Polynomials

Polynomials of degree at most 2 over the wires, as sorted monomials, and the polynomial normal form of a row.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Monomial `(i, j)` with `i ≤ j` is wire `i` times wire `j`, and wire 0 is ONE. -/
abbrev Poly (p : ℕ) := List ((ℕ × ℕ) × ZMod p)

namespace Poly

/-- Whether monomial `m` is `n` or comes before it. -/
def le (m n : ℕ × ℕ) : Bool := m.1 < n.1 || (m.1 == n.1 && m.2 ≤ n.2)

/-- `f` with its monomials in order, equal ones summed and zero terms dropped. -/
def canonical (f : Poly p) : Poly p := sumSorted (f.mergeSort fun x y ↦ le x.1 y.1)

/-- A linear form as a polynomial. -/
def ofCoeffs (a : Coefficients p) : Poly p := a.map fun (i, c) ↦ ((0, i), c)

/-- `f + g` for `f` and `g` in order. -/
def add (f g : Poly p) : Poly p := sumSorted (f.merge g fun x y ↦ le x.1 y.1)

/-- `f - g` for `f` and `g` in order. -/
def sub (f g : Poly p) : Poly p :=
  let _ : Neg (ZMod p) := inferInstance
  add f (g.map fun (m, c) ↦ (m, -c))

def scale (k : ZMod p) (f : Poly p) : Poly p :=
  if k.val == 0 then [] else
  let _ : Mul (ZMod p) := inferInstance
  f.map fun (m, c) ↦ (m, k * c)

/-- `a * b` for linear forms `a` and `b`. -/
def mul (a b : Coefficients p) : Poly p :=
  let _ : Mul (ZMod p) := inferInstance
  canonical (a.flatMap fun (i, c) ↦ b.map fun (j, d) ↦ ((min i j, max i j), c * d))

end Poly

/-- The polynomial of `l ⋆ r` from the linear forms and polynomials of its operands, when it has at
most `cap` monomials. An operand with a linear form needs no polynomial. -/
def combinePoly (cap : ℕ) (op : BinaryOp) (la lb : Option (Coefficients p))
    (a b : Option (Poly p)) : Option (Poly p) :=
  let polyOf (l : Option (Coefficients p)) (f : Option (Poly p)) := f <|> l.map Poly.ofCoeffs
  let f := match op, la, lb with
    | .add, _, _ => (polyOf la a).bind fun x ↦ (polyOf lb b).map (Poly.add x)
    | .sub, _, _ => (polyOf la a).bind fun x ↦ (polyOf lb b).map (Poly.sub x)
    | .mul, some x, some y => if x.length * y.length ≤ cap then some (Poly.mul x y) else none
    | .mul, some x, none => (constantOf? x).bind fun k ↦ b.map (Poly.scale k)
    | .mul, none, some y => (constantOf? y).bind fun k ↦ a.map (Poly.scale k)
    | .mul, none, none => none
  f.filter (·.length ≤ cap)

/-- A row in polynomial normal form. `poly f` is `f = 0` with `f` the monic `A * B - C` of a
quadratic row. A linear row, or a row whose product has more than the cap's monomials, keeps its
`RowForm`. -/
inductive PolyRow (p : ℕ) where
  | poly (f : Poly p)
  | form (r : RowForm)
  deriving BEq, Hashable

/-- The polynomial normal form of `q`, `A * B` expanded when `q` is quadratic and the product has
at most `cap` monomials. -/
def _root_.Clap.ConstraintSystem.NormalQuadratic.polyForm (cap : ℕ) (q : NormalQuadratic p) : PolyRow p :=
  let A := canonical q.A
  let B := canonical q.B
  if (constantOf? A).isSome || (constantOf? B).isSome || A.length * B.length > cap then .form q.normal
  else .poly (monic (Poly.sub (Poly.mul A B) (Poly.ofCoeffs (canonical q.C)))).1

/-- Whether a polynomial normal form is `0 = 0`. -/
def PolyRow.trivial : PolyRow p → Bool
  | .poly f => f.isEmpty
  | .form r => r.trivial

end Clap.Opt
