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

/-- Maximum net nonzero fill-in allowed when eliminating a linear wire. -/
def fillCap : ℕ := 64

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

/-- Selected pivot wire and coefficient for `d = 0` when within the `cap` bound. -/
def pivot? (numInputs numWires cap : ℕ) (occs mulOccs : Array ℕ) (d : Coefficients p) :
    Option (ℕ × ZMod p) :=
  if d.length > (if cap == 1 then 2 else maxTerms + 1) then none else
  let cand := d.foldl (init := none) fun best (i, c) ↦
    if numInputs < i && i < numWires then
      match best with
      | some (j, _) =>
        let take :=
          if cap == 1 then j ≤ i
          else
            let oi := occs[i]?.getD 0
            let oj := occs[j]?.getD 0
            let zi := (mulOccs[i]?.getD 0) == 0
            let zj := (mulOccs[j]?.getD 0) == 0
            oi < oj || (oi == oj && ((zi && !zj) || (zi == zj && j ≤ i)))
        if take then some (i, c) else best
      | none => some (i, c)
    else best
  match cand with
  | none => none
  | some (v, c) =>
    if cap == 1 || (occs[v]?.getD 0 - 1) * (d.length - 2) ≤ d.length + cap then some (v, c)
    else none

/-- `θ` with `d = 0` solved for its chosen pivot wire when within the `cap` bound. -/
def solve (θ : Subst p) (numInputs cap : ℕ) (occs mulOccs : Array ℕ) (d : Coefficients p) :
    Subst p × Bool :=
  match pivot? numInputs θ.forms.size cap occs mulOccs d with
  | none => (θ, false)
  | some (v, c) => (⟨θ.forms.set! v (some (scaled (-inv c) (d.filter (·.1 != v))))⟩, true)

/-- `solve` on `d` resolved under `θ`. -/
def union (θ : Subst p) (numInputs cap : ℕ) (occs mulOccs : Array ℕ) (d : Coefficients p) :
    Subst p × Bool :=
  let (d, θ) := θ.resolveCoeffs d
  θ.solve numInputs cap occs mulOccs d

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
def evalGate (gate : Gate) (values : List (ExprRef × ZMod p)) : Array (ZMod p) :=
  let hi := values.foldl (fun m (r, _) ↦ max m (r + 1)) 0
  let cache : ValueCache p := values.foldl (fun c (r, v) ↦ c.set! r (some v)) (.replicate hi none)
  WitnessGenerator.gateWitness cache #[] gate

/-- A gate whose operands are constant has the values its witness step computes. -/
def constants (gate : Gate) (args : List ExprRef)
    (forms : List (Option (Coefficients p))) (start : ℕ) : Array (Coefficients p) :=
  let values := (args.zip forms).mapM fun (r, f) ↦ (f.bind constantOf?).map (r, ·)
  match values.map (evalGate gate) with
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
    let (θ, replaced) := θ.union numInputs 1 #[] #[] e
    (θ, changed || replaced)

/-- `θ` with the equalities of every gate in order, each gate seen under the replacements so far,
and whether a wire was replaced. -/
def gateSweep (circuit : Circuit) (σ : HashConsSt p) (numInputs : ℕ) (θ : Subst p) :
    Subst p × Bool :=
  let one : ZMod p := 1
  let (θ, changed, _) :=
    foldIdx circuit (θ, false, ({} : Keys p), ({} : Repeats), ({} : Widths), numInputs + 1)
      fun (θ, changed, keys, reps, widths, start) gate _ ↦
        let args := Gate.args gate
        let hi := min σ.size (args.foldl (fun m r ↦ max m (r + 1)) 0)
        let (keys, θ) := foldRange keys.ids.size hi (keys, θ) (walkNode σ one)
        let n := gateSlots gate
        let ids := args.map fun r ↦ keys.ids[r]?.getD (σ.size + r)
        let (eqs₁, reps) := if n == 0 then (#[], reps) else repeated (p := p) reps gate ids start
        let eqs₂ := if n == 0 then #[] else
          constants gate args (args.map (keys.forms[·]?.join)) start
        let (eqs₃, widths) := match gate with
          | .num2bits w _ => overlap widths w ids start
          | _ => (#[], widths)
        let (θ, changed) := addAll numInputs (θ, changed) (eqs₁ ++ eqs₂ ++ eqs₃)
        (θ, changed, keys, reps, widths, start + n)
  (θ, changed)

/-! ## Rows -/

/-- Side-occurrence count of each positive wire below `numWires` across `rows`. -/
def occsOf (numWires : ℕ) (rows : Array (NormalQuadratic p)) : Array ℕ :=
  let side (acc : Array ℕ × Array ℕ) (stamp : ℕ) (a : Coefficients p) : Array ℕ × Array ℕ :=
    a.foldl (init := acc) fun (occs, mark) (i, c) ↦
      if 0 < i && i < numWires && c.val != 0 && mark[i]?.getD 0 != stamp then
        (occs.modify i (· + 1), mark.setIfInBounds i stamp)
      else (occs, mark)
  (foldIdx rows (Array.replicate numWires 0, Array.replicate numWires 0) fun acc q j ↦
    let acc := side acc (3 * j + 1) q.A
    let acc := side acc (3 * j + 2) q.B
    side acc (3 * j + 3) q.C).1

/-- Updated side-occurrence counts after eliminating pivot `v` using row `d = 0`. -/
def updateOccs (occs : Array ℕ) (v : ℕ) (d : Coefficients p) : Array ℕ :=
  let ov := occs[v]?.getD 0
  let occs := d.foldl (init := occs) fun occs (w, _) ↦
    if 0 < w && w != v then occs.modify w fun ow ↦ (ow + ov) - 2 else occs
  occs.setIfInBounds v 0

/-- Updated side-occurrence counts after eliminating pivot `v` from a pairwise quadratic difference `d = 0`. -/
def updateOccsQuad (occs : Array ℕ) (v : ℕ) (d : Coefficients p) : Array ℕ :=
  let ov := occs[v]?.getD 0
  let occs := d.foldl (init := occs) fun occs (w, _) ↦
    if 0 < w && w != v then occs.modify w fun ow ↦ (ow + ov) - 1 else occs
  occs.setIfInBounds v 0

/-- Multiplicative side-occurrence count of each positive wire below `numWires` across non-linear rows. -/
def mulOccsOf (numWires : ℕ) (rows : Array (NormalQuadratic p)) : Array ℕ :=
  let side (acc : Array ℕ × Array ℕ) (stamp : ℕ) (a : Coefficients p) : Array ℕ × Array ℕ :=
    a.foldl (init := acc) fun (occs, mark) (i, c) ↦
      if 0 < i && i < numWires && c.val != 0 && mark[i]?.getD 0 != stamp then
        (occs.modify i (· + 1), mark.setIfInBounds i stamp)
      else (occs, mark)
  (foldIdx rows (Array.replicate numWires 0, Array.replicate numWires 0) fun acc q j ↦
    if (linearForm? q.A q.B q.C).isSome then acc
    else
      let acc := side acc (2 * j + 1) q.A
      side acc (2 * j + 2) q.B).1

/-- Updated multiplicative occurrence counts after eliminating pivot `v` using row `d = 0`. -/
def updateMulOccs (mulOccs : Array ℕ) (v : ℕ) (d : Coefficients p) : Array ℕ :=
  let mv := mulOccs[v]?.getD 0
  let mulOccs :=
    if mv == 0 then mulOccs
    else d.foldl (init := mulOccs) fun mulOccs (w, _) ↦
      if 0 < w && w != v then mulOccs.modify w (· + mv) else mulOccs
  mulOccs.setIfInBounds v 0

/-- The wires of `a` past the inputs, then `acc`. -/
def wiresPast (numInputs : ℕ) (a : Coefficients p) (acc : List ℕ) : List ℕ :=
  a.foldl (fun ws (i, _) ↦ if numInputs < i then i :: ws else ws) acc

/-- Whether no wire of `ws` is replaced. -/
def unreplaced (θ : Subst p) (ws : List ℕ) : Bool := ws.all fun w ↦ (θ.form? w).isNone

/-- Row `q` under `θ` solved for a pivot wire when linear and within the `cap` bound. -/
def visit (numInputs cap : ℕ) (occs mulOccs : Array ℕ) (θ : Subst p) (q : NormalQuadratic p) :
    Subst p × Array ℕ × Array ℕ × Bool × List ℕ :=
  let (A, θ) := θ.resolveCoeffs q.A
  let (B, θ) := θ.resolveCoeffs q.B
  match linearForm? A B q.C with
  | none => (θ, occs, mulOccs, false, wiresPast numInputs A (wiresPast numInputs B []))
  | some L =>
    let (d, θ) := θ.resolveCoeffs L
    let numWires := θ.forms.size
    match θ.solve numInputs cap occs mulOccs d with
    | (θ, true) =>
      let (occs, mulOccs) := match Subst.pivot? numInputs numWires cap occs mulOccs d with
        | some (v, _) => (updateOccs occs v d, updateMulOccs mulOccs v d)
        | none => (occs, mulOccs)
      (θ, occs, mulOccs, true, [])
    | (θ, false) => (θ, occs, mulOccs, false, wiresPast numInputs d [])

/-- `visit` on each dirty row in order while threading updated occurrence counts. -/
def sweep (rows : Rows p) (cap : ℕ) (occs mulOccs : Array ℕ) (θ : Subst p)
    (seen : Array (Option (List ℕ))) :
    Subst p × Array ℕ × Array ℕ × Array (Option (List ℕ)) × Bool :=
  foldIdx rows.rows (θ, occs, mulOccs, seen, false) fun (θ, occs, mulOccs, seen, changed) q i ↦
    if (match seen[i]? with | some (some ws) => unreplaced θ ws | _ => false) then
      (θ, occs, mulOccs, seen, changed)
    else
      let (θ, occs, mulOccs, replaced, ws) := visit rows.numInputs cap occs mulOccs θ q
      (θ, occs, mulOccs, seen.set! i (some ws), changed || replaced)

/-- Row `q` matched against earlier monic quadratic keys in `seen` to solve an implied linear difference. -/
def quadVisit (numInputs cap : ℕ) (occs mulOccs : Array ℕ) (θ : Subst p)
    (seen : Std.HashMap (QuadKey p) (Coefficients p)) (q : NormalQuadratic p) :
    Subst p × Array ℕ × Array ℕ × Std.HashMap (QuadKey p) (Coefficients p) × Bool :=
  let (A, θ) := θ.resolveCoeffs q.A
  let (B, θ) := θ.resolveCoeffs q.B
  match linearForm? A B q.C with
  | some _ => (θ, occs, mulOccs, seen, false)
  | none =>
    let (C, θ) := θ.resolveCoeffs q.C
    match quadEntry? A B C with
    | none => (θ, occs, mulOccs, seen, false)
    | some (qk, Lm) =>
      match seen[qk]? with
      | none => (θ, occs, mulOccs, seen.insert qk Lm, false)
      | some L₀ =>
        let (d, θ) := θ.resolveCoeffs (Lm ++ negated L₀)
        if d.isEmpty then (θ, occs, mulOccs, seen, false) else
        let numWires := θ.forms.size
        match θ.solve numInputs cap occs mulOccs d with
        | (θ, true) =>
          let (occs, mulOccs) := match Subst.pivot? numInputs numWires cap occs mulOccs d with
            | some (v, _) => (updateOccsQuad occs v d, updateMulOccs mulOccs v d)
            | none => (occs, mulOccs)
          (θ, occs, mulOccs, seen, true)
        | (θ, false) => (θ, occs, mulOccs, seen, false)

/-- `quadVisit` on each row in order while threading seen quadratic keys and occurrence counts. -/
def quadSweep (rows : Rows p) (cap : ℕ) (occs mulOccs : Array ℕ) (θ : Subst p) :
    Subst p × Array ℕ × Array ℕ × Bool :=
  let (θ, occs, mulOccs, _, changed) :=
    foldIdx rows.rows
      (θ, occs, mulOccs, (Std.HashMap.emptyWithCapacity rows.rows.size :
        Std.HashMap (QuadKey p) (Coefficients p)), false)
      fun (θ, occs, mulOccs, seen, changed) q _ ↦
        let (θ, occs, mulOccs, seen, replaced) := quadVisit rows.numInputs cap occs mulOccs θ seen q
        (θ, occs, mulOccs, seen, changed || replaced)
  (θ, occs, mulOccs, changed)

/-! ## Driver -/

/-- Substitution built in rounds of gate equalities, row equalities, linear eliminations and quadratic deductions. -/
def build (circuit : Circuit) (σ : HashConsSt p) (rows : Rows p) : Subst p :=
  let occs := occsOf rows.numWires rows.rows
  let mulOccs := mulOccsOf rows.numWires rows.rows
  go rounds occs mulOccs ⟨.replicate rows.numWires none⟩ (.replicate rows.rows.size none)
    (.replicate rows.rows.size none)
where
  go : ℕ → Array ℕ → Array ℕ → Subst p → Array (Option (List ℕ)) → Array (Option (List ℕ)) → Subst p
    | 0, _, _, θ, _, _ => θ.flatten
    | n + 1, occs, mulOccs, θ, equalities, eliminations =>
      let (θ, c₀) := gateSweep circuit σ rows.numInputs θ
      let (θ, occs, mulOccs, equalities, c₁) := sweep rows 1 occs mulOccs θ equalities
      let (θ, occs, mulOccs, eliminations, c₂) := sweep rows fillCap occs mulOccs θ eliminations
      let (θ, occs, mulOccs, c₃) := quadSweep rows fillCap occs mulOccs θ
      if c₀ || c₁ || c₂ || c₃ then go n occs mulOccs θ equalities eliminations else θ.flatten

/-- The rows under the substitution. -/
def run (circuit : Circuit) (σ : HashConsSt p) (rows : Rows p) : Rows p × RowsOrigin :=
  let θ := build circuit σ rows
  ({ rows with rows := mapLoop rows.rows θ.row }, .id)

end Clap.Opt.UnionFind
