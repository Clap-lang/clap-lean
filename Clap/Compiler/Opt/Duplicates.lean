import Clap.Compiler.Opt.Poly

/-!
# Duplicate rows

The pass that drops rows that are `0 = 0` or repeat an earlier row up to a nonzero factor.
-/

namespace Clap.Opt.Duplicates

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- A row up to a nonzero factor. `lin L` is `L = 0` with `L` monic. `poly f` is `f = 0` with `f`
the monic `A * B - C`. `quad A B C` is `A * B = C` with `A` and `B` monic and in order. -/
inductive Key (p : ℕ) where
  | lin (L : List (ℕ × ℕ))
  | poly (f : Poly p)
  | quad (A B C : List (ℕ × ℕ))
  deriving BEq, Hashable

/-- Whether a key is `0 = 0`. -/
def Key.trivial : Key p → Bool
  | .lin L => L.isEmpty
  | .poly f => f.isEmpty
  | .quad .. => false

/-- The key of `q`. A product with more than `polyTerms` monomials keeps its factors. -/
def keyOf (q : NormalQuadratic p) : Key p :=
  let A := canonical q.A
  let B := canonical q.B
  let C := canonical q.C
  match linearForm? A B C with
  | some L => .lin (key (monic (canonical L)).1)
  | none =>
    if A.length * B.length ≤ polyTerms then
      .poly (monic (Poly.sub (Poly.mul A B) (Poly.ofCoeffs C))).1
    else
      let (A, u) := monic A
      let (B, v) := monic B
      let uv := u * v
      let C := key (if uv.val == 1 then C else scaled uv C)
      let (A, B) := (key A, key B)
      if B.lex A (fun x y ↦ decide (Prod.lexLt x y)) then .quad B A C else .quad A B C

/-- The indices of the rows that are not `0 = 0` and repeat no earlier row. -/
def keep (rows : Rows p) : Array ℕ :=
  (foldIdx rows.rows ((Std.HashSet.emptyWithCapacity rows.rows.size : Std.HashSet (Key p)),
      (#[] : Array ℕ)) fun (seen, kept) q i ↦
    let k := keyOf q
    if k.trivial then (seen, kept) else
    let (repeated, seen) := seen.containsThenInsert k
    (seen, if repeated then kept else kept.push i)).2

/-- The rows that are `0 = 0` or repeat an earlier row go. -/
def run (rows : Rows p) : Rows p × RowsOrigin := rows.select (keep rows)

/-- No row is `0 = 0` and no two rows have the same key. -/
def isNormal (rows : Rows p) : Bool := (keep rows).size == rows.rows.size

end Clap.Opt.Duplicates
