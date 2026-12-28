import Clap.Compiler.Opt.Rows

/-!
# Polynomials

Polynomials of degree at most 2 over the wires, as sorted monomials.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Monomial `(i, j)` with `i ≤ j` is wire `i` times wire `j`, and wire 0 is ONE. -/
abbrev Poly (p : ℕ) := List ((ℕ × ℕ) × ZMod p)

/-- Polynomials with more monomials compare by structure. -/
def polyTerms : ℕ := 64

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
most `polyTerms` monomials. An operand with a linear form needs no polynomial. -/
def combinePoly (op : BinaryOp) (la lb : Option (Coefficients p)) (a b : Option (Poly p)) :
    Option (Poly p) :=
  let polyOf (l : Option (Coefficients p)) (f : Option (Poly p)) := f <|> l.map Poly.ofCoeffs
  let f := match op, la, lb with
    | .add, _, _ => (polyOf la a).bind fun x ↦ (polyOf lb b).map (Poly.add x)
    | .sub, _, _ => (polyOf la a).bind fun x ↦ (polyOf lb b).map (Poly.sub x)
    | .mul, some x, some y => if x.length * y.length ≤ polyTerms then some (Poly.mul x y) else none
    | .mul, some x, none => (constantOf? x).bind fun k ↦ b.map (Poly.scale k)
    | .mul, none, some y => (constantOf? y).bind fun k ↦ a.map (Poly.scale k)
    | .mul, none, none => none
  f.filter (·.length ≤ polyTerms)

/-- Canonical monic key of a homogeneous degree-2 product. -/
inductive QuadKey (p : ℕ) where
  | poly (f : Poly p)
  | quad (A B : List (ℕ × ℕ))
  deriving BEq, Hashable

/-- Monic quadratic key and matching scaled affine form of canonical `A * B = C`. -/
def quadEntry? (A B C : Coefficients p) : Option (QuadKey p × Coefficients p) :=
  let (a₀, Ah) := splitConst A
  let (b₀, Bh) := splitConst B
  if Ah.isEmpty || Bh.isEmpty then none else
  let L := quadRHS a₀ Ah b₀ Bh C
  if Ah.length * Bh.length ≤ polyTerms then
    let (P, u) := monic (Poly.mul Ah Bh)
    if P.isEmpty then none else
    some (.poly P, if u.val == 1 then L else scaled u L)
  else
    let _ : Mul (ZMod p) := inferInstance
    let (Ah', uA) := monic Ah
    let (Bh', uB) := monic Bh
    let u := uA * uB
    let Lm := if u.val == 1 then L else scaled u L
    let (kA, kB) := (key Ah', key Bh')
    let qk := if kB.lex kA (fun x y ↦ decide (Prod.lexLt x y)) then .quad kB kA else .quad kA kB
    some (qk, Lm)

end Clap.Opt
