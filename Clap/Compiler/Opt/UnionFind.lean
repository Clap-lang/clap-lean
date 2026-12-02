import Clap.Compiler.Opt.Poly
import Clap.Model.WitnessGenerator.toWg

/-!
# Union-find

`unionFind` replaces wires that hold the same value by one of them. Gates and rows give equalities
between wires, and a union-find collects them in rounds as a substitution of wires by linear
forms. ONE and the inputs are never replaced. The rows are the ones the lowering gives the
circuit.
-/

namespace Clap.Opt.UnionFind

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Linear forms with more terms compare by structure. -/
def maxTerms : ℕ := 512

/-- The most terms of the form an eliminated wire becomes. -/
def cap : ℕ := 16

/-- The most rounds. -/
def rounds : ℕ := 8

/-! ## Substitution -/

/-- `a` with each wire `i` replaced by `θ i`. -/
def substCoeffs (θ : ℕ → Coefficients p) (a : Coefficients p) : Coefficients p :=
  let _ : Mul (ZMod p) := inferInstance
  canonical (a.flatMap fun (i, c) ↦ (θ i).map fun (j, d) ↦ (j, c * d))

/-- A linear form for some wires, each other wire stands for itself. -/
structure Subst (p : ℕ) where
  forms : Array (Option (Coefficients p))

namespace Subst

/-- The form of wire `i` when it is replaced. -/
@[inline] def form? (θ : Subst p) (i : ℕ) : Option (Coefficients p) := θ.forms[i]?.join

/-- The form of wire `i`. -/
def apply (θ : Subst p) (i : ℕ) : Coefficients p := (θ.form? i).getD [(i, 1)]

/-- `a` under `θ`, in canonical order. -/
def coeffs (θ : Subst p) (a : Coefficients p) : Coefficients p :=
  if a.any fun (i, _) ↦ (θ.form? i).isSome then
    let one : ZMod p := 1
    substCoeffs (fun i ↦ (θ.form? i).getD [(i, one)]) a
  else canonical a

/-- `q` under `θ`. -/
def row (θ : Subst p) (q : NormalQuadratic p) : NormalQuadratic p :=
  ⟨θ.coeffs q.A, θ.coeffs q.B, θ.coeffs q.C⟩

/-- `θ` with the form of `i`, and of every wire it reaches, over wires that are not replaced. The
wires a form reaches are rewritten first. -/
def find (θ : Subst p) (i : ℕ) : Subst p :=
  match θ.form? i with
  | some f =>
    if f.any fun (j, _) ↦ (θ.form? j).isSome then
      ⟨go 1 θ.forms [(i, false)] ((θ.forms.size + 1) * (θ.forms.size + 1))⟩
    else θ
  | none => θ
where
  /-- The stack holds wires to visit, and wires whose form is ready to rewrite. -/
  go (one : ZMod p) (forms : Array (Option (Coefficients p))) (stack : List (ℕ × Bool)) :
      ℕ → Array (Option (Coefficients p))
    | 0 => forms
    | fuel + 1 =>
      match stack with
      | [] => forms
      | (v, ready) :: rest =>
        match forms[v]?.join with
        | none => go one forms rest fuel
        | some f =>
          if ready then
            let flat := substCoeffs (fun j ↦ (forms[j]?.join).getD [(j, one)]) f
            go one (forms.set! v (some flat)) rest fuel
          else
            let pending := f.filterMap fun (j, _) ↦
              if (forms[j]?.join).isSome then some (j, false) else none
            if pending.isEmpty then go one forms rest fuel
            else go one forms (pending ++ (v, true) :: rest) fuel

/-- `a` over wires that are not replaced, and `θ` with the wires on the way resolved. -/
def resolveCoeffs (θ : Subst p) (a : Coefficients p) : Coefficients p × Subst p :=
  let θ := a.foldl (fun θ (i, _) ↦ θ.find i) θ
  (θ.coeffs a, θ)

/-- `θ` with each form over wires that are not replaced. -/
def flatten (θ : Subst p) : Subst p :=
  foldRange 0 θ.forms.size θ find

/-- `θ` with `d = 0` solved for a wire past the inputs, the one in the fewest `uses` and the largest
of those, unless `d` has more than `cap + 1` terms. Also whether it changed. `d` is over wires that
are not replaced. -/
def solve (θ : Subst p) (numInputs cap : ℕ) (uses : Array ℕ) (d : Coefficients p) :
    Subst p × Bool :=
  if d.length > cap + 1 then (θ, false) else
  let pivot := d.foldl (init := none) fun best (i, c) ↦
    if numInputs < i && i < θ.forms.size then
      match best with
      | some (j, _) => if uses[i]?.getD 0 ≤ uses[j]?.getD 0 then some (i, c) else best
      | none => some (i, c)
    else best
  match pivot with
  | none => (θ, false)
  | some (v, c) => (⟨θ.forms.set! v (some (scaled (-inv c) (d.filter (·.1 != v))))⟩, true)

/-- `solve` on `d` resolved under `θ`. -/
def union (θ : Subst p) (numInputs cap : ℕ) (uses : Array ℕ) (d : Coefficients p) :
    Subst p × Bool :=
  let (d, θ) := θ.resolveCoeffs d
  θ.solve numInputs cap uses d

end Subst

/-! ## Operand keys -/

/-- A heap node under the replacements so far. -/
inductive NodeKey (p : ℕ) where
  | form (f : Coefficients p)
  | poly (f : Poly p)
  | binary (op : BinaryOp) (l r : ℕ)
  deriving BEq, Hashable

/-- Keys of the heap nodes walked so far. Equal keys mean equal values. -/
structure Keys (p : ℕ) where
  /-- the linear form of each node, if it has one -/
  forms : Array (Option (Coefficients p)) := #[]
  /-- the polynomial of each node without a linear form, if it has one -/
  polys : Array (Option (Poly p)) := #[]
  /-- the first node with the same key as each node -/
  ids : Array ℕ := #[]
  index : Std.HashMap (NodeKey p) ℕ := {}

/-- The linear form of `l ⋆ r` from the forms of its operands. -/
def combine (op : BinaryOp) (a b : Option (Coefficients p)) : Option (Coefficients p) :=
  match op, a, b with
  | .add, some x, some y => some (canonical (x ++ y))
  | .sub, some x, some y =>
    let _ : Neg (ZMod p) := inferInstance
    some (canonical (x ++ y.map fun (i, c) ↦ (i, -c)))
  | .mul, some x, some y => mulLinear? x y
  | .mul, some x, none => if isZeroForm x then some [] else none
  | .mul, none, some y => if isZeroForm y then some [] else none
  | _, _, _ => none

/-- `keys` with node `r` of `σ` added, and `θ` with the wires it reads resolved. `one` is 1. -/
def walkNode (σ : HashConsSt p) (one : ZMod p) (acc : Keys p × Subst p) (r : ℕ) :
    Keys p × Subst p :=
  let (⟨forms, polys, ids, index⟩, θ) := acc
  let (form, poly, nodeKey, θ) :
      Option (Coefficients p) × Option (Poly p) × NodeKey p × Subst p :=
    match σ.exprs[r]? with
    | some (.c k) => let f := if k.val == 0 then [] else [(0, k)]; (some f, none, .form f, θ)
    | some (.v s) =>
      let θ := θ.find (s + 1)
      let f := (θ.form? (s + 1)).getD [(s + 1, one)]
      (some f, none, .form f, θ)
    | some (.binary_op l r' op) =>
      let la := forms[l]?.join
      let lb := forms[r']?.join
      let form := (combine op la lb).filter (·.length ≤ maxTerms)
      let poly := if form.isNone then combinePoly op la lb (polys[l]?.join) (polys[r']?.join)
        else none
      let key : NodeKey p := match form, poly with
        | some f, _ => .form f
        | none, some g => .poly g
        | none, none => .binary op (ids[l]?.getD l) (ids[r']?.getD r')
      (form, poly, key, θ)
    | none => (none, none, .binary .add r r, θ)
  let (first, index) := index.getThenInsertIfNew? nodeKey r
  (⟨forms.push form, polys.push poly, ids.push (first.getD r), index⟩, θ)

/-! ## Gates -/

/-- A gate's kind and parameters. -/
def shape : Gate → ℕ × List ℕ
  | .eq0 _ => (0, [])
  | .share _ => (1, [])
  | .isZero _ => (2, [])
  | .num2bits w _ => (3, [w])
  | .fpmul w k .. => (4, [w, k])

/-- The first slot of the first gate with each kind, parameters and operand keys. -/
abbrev Repeats := Std.HashMap ((ℕ × List ℕ) × List ℕ) ℕ

/-- A gate with the kind, parameters and operand keys of an earlier gate has its slots. -/
def repeated (reps : Repeats) (gate : Gate) (ids : List ℕ) (start : ℕ) :
    Array (Coefficients p) × Repeats :=
  match reps.getThenInsertIfNew? (shape gate, ids) start with
  | (some first, reps) =>
    (foldRange 0 (gateSlots gate) #[] fun eqs i ↦ eqs.push [(first + i, 1), (start + i, -1)], reps)
  | (none, reps) => (#[], reps)

/-- The values the witness step of `gate` gives when its operands hold these constants. -/
def evalGate (σ : HashConsSt p) (gate : Gate) (values : List (ExprRef × ZMod p)) :
    Option (Array (ZMod p)) :=
  let hi := values.foldl (fun m (r, _) ↦ max m (r + 1)) 0
  let cache : ValueCache p := values.foldl (fun c (r, v) ↦ c.set! r (some v)) (.replicate hi none)
  -- The fpmul step reads constants it makes, which can sit below its operands.
  let done := match gate with
    | .fpmul .. => 0
    | _ => hi
  match ((WitnessGenerator.runStep (cache, done, #[]) (gate, 0)).run.run σ).1 with
  | .ok (_, _, trace) => some trace
  | .error _ => none

/-- A gate whose operands are constant has the values its witness step computes. -/
def constants (σ : HashConsSt p) (gate : Gate) (args : List ExprRef)
    (forms : List (Option (Coefficients p))) (start : ℕ) : Array (Coefficients p) :=
  let values := (args.zip forms).mapM fun (r, f) ↦ (f.bind constantOf?).map (r, ·)
  match values.bind (evalGate σ gate) with
  | some outputs =>
    foldIdx outputs #[] fun eqs v i ↦ eqs.push (insertCoeff 0 (-v) [(start + i, 1)])
  | none => #[]

/-- The width and first slot of the num2bits gates on each operand key, one per width. -/
abbrev Widths := Std.HashMap (List ℕ) (Array (ℕ × ℕ))

/-- A num2bits of width `w` shares its low bits with each earlier num2bits of another width on the
same operand keys, and the high bits of the wider one are 0. -/
def overlap (widths : Widths) (w : ℕ) (ids : List ℕ) (start : ℕ) :
    Array (Coefficients p) × Widths :=
  match widths.getThenInsertIfNew? ids #[(w, start)] with
  | (none, widths) => (#[], widths)
  | (some before, widths) =>
    let eqs := foldIdx before (#[] : Array (Coefficients p)) fun eqs (w₁, s₁) _ ↦
      if w₁ == w then eqs else
      let eqs := foldRange 0 (min w₁ w) eqs fun eqs i ↦ eqs.push [(s₁ + i, 1), (start + i, -1)]
      let eqs := foldRange w w₁ eqs fun eqs i ↦ eqs.push [(s₁ + i, 1)]
      foldRange w₁ w eqs fun eqs i ↦ eqs.push [(start + i, 1)]
    (eqs, if before.any (·.1 == w) then widths else widths.insert ids (before.push (w, start)))

/-- `θ` with each equality, which replaces a wire when the rest is one term, and whether a wire was
replaced. -/
def addAll (numInputs : ℕ) (acc : Subst p × Bool) (eqs : Array (Coefficients p)) : Subst p × Bool :=
  foldIdx eqs acc fun (θ, changed) e _ ↦
    let (θ, replaced) := θ.union numInputs 1 #[] e
    (θ, changed || replaced)

/-- `θ` with the equalities of every gate in order, each gate seen under the replacements so far,
and whether a wire was replaced. -/
def gateSweep (circuit : Circuit) (σ : HashConsSt p) (numInputs : ℕ) (θ : Subst p) :
    Subst p × Bool :=
  let one : ZMod p := 1
  let (θ, changed, _) :=
    foldIdx circuit (θ, false, ({} : Keys p), ({} : Repeats), ({} : Widths), numInputs + 1)
      fun (θ, changed, keys, reps, widths, start) gate _ ↦
        let args := WitnessGenerator.gateArgs gate
        let hi := min σ.size (args.foldl (fun m r ↦ max m (r + 1)) 0)
        let (keys, θ) := foldRange keys.ids.size hi (keys, θ) (walkNode σ one)
        let n := gateSlots gate
        let ids := args.map fun r ↦ keys.ids[r]?.getD (σ.size + r)
        let (eqs₁, reps) := if n == 0 then (#[], reps) else repeated (p := p) reps gate ids start
        let eqs₂ := if n == 0 then #[] else
          constants σ gate args (args.map (keys.forms[·]?.join)) start
        let (eqs₃, widths) := match gate with
          | .num2bits w _ => overlap widths w ids start
          | _ => (#[], widths)
        let (θ, changed) := addAll numInputs (θ, changed) (eqs₁ ++ eqs₂ ++ eqs₃)
        (θ, changed, keys, reps, widths, start + n)
  (θ, changed)

/-! ## Rows -/

/-- The number of rows each wire is in. -/
def usesOf (numWires : ℕ) (rows : Array (NormalQuadratic p)) : Array ℕ :=
  (foldIdx rows (Array.replicate numWires 0, Array.replicate numWires 0) fun (uses, mark) q j ↦
    let (ws, mark) := wiresOf mark (j + 1) q
    (ws.foldl (fun uses i ↦ uses.modify i (· + 1)) uses, mark)).1

/-- The wires of `a` past the inputs, then `acc`. -/
def wiresPast (numInputs : ℕ) (a : Coefficients p) (acc : List ℕ) : List ℕ :=
  a.foldl (fun ws (i, _) ↦ if numInputs < i then i :: ws else ws) acc

/-- Whether no wire of `ws` is replaced. -/
def unreplaced (θ : Subst p) (ws : List ℕ) : Bool := ws.all fun w ↦ (θ.form? w).isNone

/-- Row `q` under `θ` solved for a wire when it is linear and the rest has at most `cap` terms,
whether a wire was replaced, and the wires whose replacement can change the outcome. -/
def visit (numInputs cap : ℕ) (uses : Array ℕ) (θ : Subst p) (q : NormalQuadratic p) :
    Subst p × Bool × List ℕ :=
  let (A, θ) := θ.resolveCoeffs q.A
  let (B, θ) := θ.resolveCoeffs q.B
  match linearForm? A B q.C with
  | none => (θ, false, wiresPast numInputs A (wiresPast numInputs B []))
  | some L =>
    let (d, θ) := θ.resolveCoeffs L
    match θ.solve numInputs cap uses d with
    | (θ, true) => (θ, true, [])
    | (θ, false) => (θ, false, wiresPast numInputs d [])

/-- `visit` on each row in order, and whether a wire was replaced. A row whose wires were not
replaced since its last visit is skipped. -/
def sweep (rows : Rows p) (cap : ℕ) (uses : Array ℕ) (θ : Subst p)
    (seen : Array (Option (List ℕ))) : Subst p × Array (Option (List ℕ)) × Bool :=
  foldIdx rows.rows (θ, seen, false) fun (θ, seen, changed) q i ↦
    if (match seen[i]? with | some (some ws) => unreplaced θ ws | _ => false) then
      (θ, seen, changed)
    else
      let (θ, replaced, ws) := visit rows.numInputs cap uses θ q
      (θ, seen.set! i (some ws), changed || replaced)

/-! ## Driver -/

/-- The substitution for `rows`. Each round adds the equalities of the gates, then each row that is
`x = c * y` or `x = k`, then eliminates the wire in the fewest rows with each linear row. Rounds run
until one replaces no wire. -/
def build (circuit : Circuit) (σ : HashConsSt p) (rows : Rows p) : Subst p :=
  let uses := usesOf rows.numWires rows.rows
  go uses rounds ⟨.replicate rows.numWires none⟩ (.replicate rows.rows.size none)
    (.replicate rows.rows.size none)
where
  go (uses : Array ℕ) : ℕ → Subst p → Array (Option (List ℕ)) → Array (Option (List ℕ)) → Subst p
    | 0, θ, _, _ => θ.flatten
    | n + 1, θ, equalities, eliminations =>
      let (θ, c₀) := gateSweep circuit σ rows.numInputs θ
      let (θ, equalities, c₁) := sweep rows 1 #[] θ equalities
      let (θ, eliminations, c₂) := sweep rows cap uses θ eliminations
      if c₀ || c₁ || c₂ then go uses n θ equalities eliminations else θ.flatten

/-- The rows under the substitution. -/
def run (circuit : Circuit) (σ : HashConsSt p) (rows : Rows p) : Rows p × RowsOrigin :=
  let θ := build circuit σ rows
  ({ rows with rows := mapLoop rows.rows θ.row }, .id)

end Clap.Opt.UnionFind
