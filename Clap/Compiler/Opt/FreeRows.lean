import Clap.Compiler.Opt.Rows

/-!
# Free rows

The pass that drops rows with a wire that no other row has. A witness of the kept rows extends to
the dropped ones.
-/

namespace Clap.Opt.FreeRows

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- A wire of `q` past the inputs that is in no other row and only in the linear part of `q`. -/
def freeWire? (numInputs : ℕ) (count : Array ℕ) (q : NormalQuadratic p) : Option ℕ :=
  let ok (i : ℕ) := numInputs < i && count[i]?.getD 0 == 1
  if !(q.A.any (ok ·.1) || q.B.any (ok ·.1) || q.C.any (ok ·.1)) then none else
  let A := canonical q.A
  let B := canonical q.B
  match linearForm? A B q.C with
  | some L => ((canonical L).find? fun (i, _) ↦ ok i).map (·.1)
  | none => ((canonical q.C).find? fun (i, _) ↦
      ok i && !(A.any (·.1 == i)) && !(B.any (·.1 == i))).map (·.1)

/-- Which rows stay, and the rows that go in order, each with its free wire. Dropping a row can free
a wire of another row, which is then visited again. -/
def drops (rows : Rows p) : Array Bool × Array (ℕ × ℕ) :=
  let n := rows.numWires
  let m := rows.rows.size
  let (count, rowSum, mark) :=
    foldIdx rows.rows (Array.replicate n 0, Array.replicate n 0, Array.replicate n 0)
      fun (count, rowSum, mark) q j ↦
        let (ws, mark) := wiresOf mark (j + 1) q
        (ws.foldl (fun count i ↦ count.modify i (· + 1)) count,
          ws.foldl (fun rowSum i ↦ rowSum.modify i (· + j)) rowSum, mark)
  go count rowSum (Array.replicate m true) mark (List.range m) #[] (m + n + 1)
where
  /-- `rowSum` is the sum of the live rows with each wire, so the one row left when its count is
  1. -/
  go (count rowSum : Array ℕ) (alive : Array Bool) (mark : Array ℕ) (stack : List ℕ)
      (dropped : Array (ℕ × ℕ)) : ℕ → Array Bool × Array (ℕ × ℕ)
    | 0 => (alive, dropped)
    | fuel + 1 =>
      match stack with
      | [] => (alive, dropped)
      | j :: rest =>
        match rows.rows[j]?, alive[j]?.getD false with
        | some q, true =>
          match freeWire? rows.numInputs count q with
          | some v =>
            let (ws, mark) := wiresOf mark (rows.rows.size + j + 1) q
            let (count, rowSum, stack) := ws.foldl (init := (count, rowSum, rest))
              fun (count, rowSum, stack) i ↦
                let count := count.modify i (· - 1)
                let rowSum := rowSum.modify i (· - j)
                if count[i]?.getD 0 == 1 && rows.numInputs < i then
                  (count, rowSum, (rowSum[i]?.getD 0) :: stack)
                else (count, rowSum, stack)
            go count rowSum (alive.set! j false) mark stack (dropped.push (j, v)) fuel
          | none => go count rowSum alive mark rest dropped fuel
        | _, _ => go count rowSum alive mark rest dropped fuel

/-- The value of `v` that makes `q` hold, from the other wires in `values`. `q` is affine in `v`. -/
def solve (q : NormalQuadratic p) (v : ℕ) (values : Array (ZMod p)) : ZMod p :=
  let f (x : ZMod p) :=
    let ev := evalCoeffs fun i ↦ if i == v then x else values[i]?.getD 0
    ev q.A * ev q.B - ev q.C
  f 0 / (f 0 - f 1)

/-- A witness of every row of `rows` from a witness `w` of the rows the dropper keeps, each dropped
row solved for its free wire, last dropped first. -/
def extend (rows : Rows p) (w : ℕ → ZMod p) : ℕ → ZMod p :=
  let ds := (drops rows).2
  let values := foldRange 0 rows.numWires #[] fun a i ↦ a.push (w i)
  let values := foldRange 0 ds.size values fun values k ↦
    match ds[ds.size - 1 - k]? with
    | some (j, v) =>
      match rows.rows[j]? with
      | some q => let x := solve q v values; values.set! v x
      | none => values
    | none => values
  fun i ↦ values[i]?.getD (w i)

/-- The rows with a wire in no other row, only in their linear part, go, until none is left. -/
def run (rows : Rows p) : Rows p × RowsOrigin :=
  let (alive, dropped) := drops rows
  if dropped.isEmpty then (rows, .id) else
  rows.select (foldIdx alive #[] fun kept a j ↦ if a then kept.push j else kept)

end Clap.Opt.FreeRows
