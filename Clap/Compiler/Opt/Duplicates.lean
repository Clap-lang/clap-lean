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
    let (a₀, Ah) := splitConst A
    let (b₀, Bh) := splitConst B
    if Ah.length * Bh.length ≤ polyTerms then
      .poly (monic (Poly.sub (Poly.mul A B) (Poly.ofCoeffs C))).1
    else
      let _ : Mul (ZMod p) := inferInstance
      let L := quadRHS a₀ Ah b₀ Bh C
      let (Ah', u) := monic Ah
      let (Bh', v) := monic Bh
      let uv := u * v
      let L' := key (if uv.val == 1 then L else scaled uv L)
      let (kA, kB) := (key Ah', key Bh')
      if kB.lex kA (fun x y ↦ decide (Prod.lexLt x y)) then .quad kB kA L' else .quad kA kB L'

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
