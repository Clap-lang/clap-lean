import Clap.Compiler.Opt.Poly4

/-!
# Post-lowering boolean reduction and wire inlining

Simplifies lowered rows using anchor-safe boolean certificates and verified single-wire inlining.
-/

namespace Clap.Opt.Inline

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- One justified boolean wire fact over a row array. -/
inductive BoolStep (p : ℕ) where
  | bitRow (row : ℕ) (wire : ℕ)
  | isZeroPair (row1 row2 : ℕ) (flag : ℕ)
  | derived (row : ℕ) (wire : ℕ) (rhs : Poly4 p)
  deriving Repr

/-- Sequence of boolean wire justification steps. -/
abbrev BoolCert (p : ℕ) := Array (BoolStep p)

/-- Maximum defining polynomial term count eligible for inlining. -/
def inlineCap : ℕ := 16

/-- Maximum post-lowering optimization rounds. -/
def rounds : ℕ := 6

/-- Fetch row `r` when it is in bounds and not marked excluded. -/
def rowAllowed (rows : Array (NormalQuadratic p)) (excluded : Array Bool) (r : ℕ) :
    Option (NormalQuadratic p) :=
  if r < rows.size && !(excluded[r]?.getD false) then rows[r]? else none

/-- Solve linear `A` such that `A * E = rem` for linear `E` and quadratic `rem`. -/
private def solveLinQuot? (rem E : Poly4 p) : Option (Poly4 p) :=
  let _ : Sub (ZMod p) := inferInstance
  let _ : Mul (ZMod p) := inferInstance
  match Poly4.vars E with
  | [] =>
    let e0 := Poly4.coeffOf [] E
    if e0.val == 0 then none else some (Poly4.scale (Opt.inv e0) rem)
  | u :: _ =>
    let eu := Poly4.coeffOf [u] E
    if eu.val == 0 then none else
    let invEu := Opt.inv eu
    let au := Poly4.coeffOf [u, u] rem * invEu
    let e0 := Poly4.coeffOf [] E
    let a0 := (Poly4.coeffOf [u] rem - au * e0) * invEu
    let rVars := Poly4.vars rem
    let varTerms := rVars.filterMap fun v ↦
      let av :=
        if v == u then au
        else
          let key := if v ≤ u then [v, u] else [u, v]
          (Poly4.coeffOf key rem - au * Poly4.coeffOf [v] E) * invEu
      if av.val == 0 then none else some ([v], av)
    let allTerms := if a0.val == 0 then varTerms else ([], a0) :: varTerms
    some (Poly4.canonical allTerms)

/-- Extract candidate `(A, E, k₁, k₂)` witnessing that `q1` and `q2` force `o` boolean. -/
def extractIsZeroWitness (q1 q2 : NormalQuadratic p) (o : ℕ) :
    Option (Poly4 p × Poly4 p × ZMod p × ZMod p) :=
  let (E?, k2) : Option (Poly4 p) × ZMod p :=
    if q2.C.isEmpty then
      match q2.A, q2.B with
      | [(w, c)], b => if w == o && c.val != 0 then (some (Poly4.ofCoeffs b), c) else (none, 0)
      | a, [(w, c)] => if w == o && c.val != 0 then (some (Poly4.ofCoeffs a), c) else (none, 0)
      | _, _ => (none, 0)
    else (none, 0)
  let (E?, k2) :=
    match E? with
    | some E => (some E, k2)
    | none =>
      if q2.A.length * q2.B.length > maxPoly4Terms then (none, 0)
      else
        let f2 := Poly4.ofQuadratic q2
        if !f2.isEmpty && f2.all (fun (m, _) ↦ m.contains o) then
          (some (Poly4.canonical (f2.map fun (m, c) ↦ (m.erase o, c))), 1)
        else (none, 0)
  match E? with
  | none => none
  | some E =>
    if q1.A.length * q1.B.length > maxPoly4Terms then none
    else
      let f1 := Poly4.ofQuadratic q1
      let k1 := -(Poly4.coeffOf [o] f1)
      if k1.val == 0 then none
      else
        let rem := Poly4.sub f1 (Poly4.scale k1 (Poly4.sub (Poly4.const 1) (Poly4.var o)))
        match solveLinQuot? rem E with
        | some A => some (A, E, k1, k2)
        | none => none

/-- Validate one `BoolStep` against non-excluded rows and prior boolean flags. -/
def checkBoolStep (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (isBool : Array Bool) (step : BoolStep p) : Option ℕ :=
  match step with
  | .bitRow r b =>
    if !(0 < b && b < isBool.size) then none
    else
      match rowAllowed rows excluded r with
      | none => none
      | some q =>
        let f := Poly4.ofQuadratic q
        let k := Poly4.coeffOf [b] f
        if k.val != 0 &&
            (Poly4.sub f (Poly4.scale k
              (Poly4.sub (Poly4.var b) (Poly4.mulRaw (Poly4.var b) (Poly4.var b))))).isEmpty then
          some b
        else none
  | .isZeroPair r1 r2 o =>
    if !(0 < o && o < isBool.size) then none
    else
      match rowAllowed rows excluded r1, rowAllowed rows excluded r2 with
      | some q1, some q2 =>
        match extractIsZeroWitness q1 q2 o with
        | some (A, E, k1, k2) =>
          if k1.val != 0 && k2.val != 0 &&
              (Poly4.sub (Poly4.ofQuadratic q1)
                (Poly4.add (Poly4.mulRaw A E)
                  (Poly4.scale k1 (Poly4.sub (Poly4.const 1) (Poly4.var o))))).isEmpty &&
              (Poly4.sub (Poly4.ofQuadratic q2)
                (Poly4.scale k2 (Poly4.mulRaw (Poly4.var o) E))).isEmpty then
            some o
          else none
        | none => none
      | _, _ => none
  | .derived r y P =>
    if !(0 < y && y < isBool.size && !Poly4.mentionsVar y P) then none
    else
      match rowAllowed rows excluded r with
      | none => none
      | some q =>
        let f := Poly4.ofQuadratic q
        let k := Poly4.coeffOf [y] f
        if k.val != 0 &&
            (Poly4.sub f (Poly4.scale k (Poly4.sub (Poly4.var y) P))).isEmpty &&
            (Poly4.reduceBool (fun b ↦ isBool[b]?.getD false)
              (Poly4.sub (Poly4.mulRaw P P) P)).isEmpty then
          some y
        else none

/-- Evaluate `cert` over non-excluded rows, skipping invalid steps. -/
def evalBoolCert (numWires : ℕ) (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (cert : BoolCert p) : Array Bool :=
  foldIdx cert (Array.replicate numWires false) fun isBool step _ ↦
    match checkBoolStep rows excluded isBool step with
    | some b => isBool.setIfInBounds b true
    | none => isBool

/-- Whether row `q` mentions wire `y` in any side. -/
def rowMentions (y : ℕ) (q : NormalQuadratic p) : Bool :=
  q.A.any (·.1 == y) || q.B.any (·.1 == y) || q.C.any (·.1 == y)

/-- Verified in-place replacement of row `j` by `q'` justified by `cert` excluding `j`. -/
def applyRowRewrite (rows : Rows p) (j : ℕ) (cert : BoolCert p) (q' : NormalQuadratic p) :
    Option (Rows p × RowsOrigin) :=
  match rows.rows[j]? with
  | none => none
  | some qj =>
    if !(Poly4.isCanonicalOver rows.numWires q'.A &&
        Poly4.isCanonicalOver rows.numWires q'.B &&
        Poly4.isCanonicalOver rows.numWires q'.C) then
      none
    else
      let excluded := (Array.replicate rows.rows.size false).setIfInBounds j true
      let B := evalBoolCert rows.numWires rows.rows excluded cert
      let isBool (b : ℕ) : Bool := B[b]?.getD false
      if (Poly4.reduceBool isBool (Poly4.sub (Poly4.ofQuadratic q') (Poly4.ofQuadratic qj))).isEmpty then
        some ({ rows with rows := rows.rows.setIfInBounds j q' }, .id)
      else none

/-- Verified single-wire inline of `y` defined by row `d` via `P_y`, dropping row `d`. -/
def applyWireInline (rows : Rows p) (y d : ℕ) (P_y : Poly4 p) (cert : BoolCert p)
    (repls : Array (ℕ × NormalQuadratic p)) : Option (Rows p × RowsOrigin) :=
  if !(rows.numInputs < y && y < rows.numWires && !Poly4.mentionsVar y P_y) then none
  else
    match rows.rows[d]? with
    | none => none
    | some qd =>
      let fd := Poly4.ofQuadratic qd
      let c := Poly4.coeffOf [y] fd
      if !(c.val != 0 && (Poly4.sub fd (Poly4.scale c (Poly4.sub (Poly4.var y) P_y))).isEmpty) then
        none
      else
        let m := rows.rows.size
        let initRepl : Array (Option (NormalQuadratic p)) := Array.replicate m none
        let initExcl : Array Bool := (Array.replicate m false).setIfInBounds d true
        let (okBuild, replMap, excluded) :=
          foldIdx repls (true, initRepl, initExcl) fun (ok, rm, ex) (j, q') _ ↦
            if !ok then (false, rm, ex)
            else if j < m && j != d && (rm[j]?.getD none).isNone then
              (true, rm.setIfInBounds j (some q'), ex.setIfInBounds j true)
            else (false, rm, ex)
        if !okBuild then none
        else
          let B := evalBoolCert rows.numWires rows.rows excluded cert
          let isBool (b : ℕ) : Bool := B[b]?.getD false
          let okRows := foldRange 0 m true fun ok i ↦
            if !ok || i == d then ok
            else
              match rows.rows[i]?, replMap[i]?.getD none with
              | some qi, some q' =>
                Poly4.isCanonicalOver rows.numWires q'.A &&
                Poly4.isCanonicalOver rows.numWires q'.B &&
                Poly4.isCanonicalOver rows.numWires q'.C &&
                !rowMentions y q' &&
                match Poly4.substVar? y P_y (Poly4.ofQuadratic qi) with
                | some subF =>
                  (Poly4.reduceBool isBool (Poly4.sub (Poly4.ofQuadratic q') subF)).isEmpty
                | none => false
              | some qi, none => !rowMentions y qi
              | none, _ => false
          if !okRows then none
          else
            let updated := foldIdx replMap rows.rows fun arr opt i ↦
              match opt with
              | some q' => arr.setIfInBounds i q'
              | none => arr
            let kept := foldRange 0 m (.emptyWithCapacity (m - 1)) fun out i ↦
              if i == d then out else out.push i
            some (Rows.select { rows with rows := updated } kept)

/-- Log of committed wire inlines for witness reconstruction. -/
abbrev InlineLog (p : ℕ) := Array (ℕ × Poly4 p)

/-- Running state of the post-lowering inline pass. -/
abbrev InlineState (p : ℕ) := (Rows p × RowsOrigin) × InlineLog p

/-- Apply a verified row rewrite to `st`, reporting whether it committed. -/
def stepRowRewrite (st : InlineState p) (j : ℕ) (cert : BoolCert p) (q' : NormalQuadratic p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyRowRewrite cur j cert q' with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified wire inline to `st`, logging `(y, P_y)` on commit. -/
def stepWireInline (st : InlineState p) (y d : ℕ) (P_y : Poly4 p) (cert : BoolCert p)
    (repls : Array (ℕ × NormalQuadratic p)) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyWireInline cur y d P_y cert repls with
  | some (next, origStep) => (((next, orig.andThen origStep), log.push (y, P_y)), true)
  | none => (((cur, orig), log), false)

/-- Replay logged wire definitions in reverse order to reconstruct a witness. -/
def applyBack (log : InlineLog p) (w : ℕ → ZMod p) : ℕ → ZMod p :=
  foldRange 0 log.size w fun cur k ↦
    match log[log.size - 1 - k]? with
    | some (y, P) => Function.update cur y (Poly4.eval cur P)
    | none => cur

/-! ## Heuristic driver -/

/-- Build wire-to-row occurrence lists and multiplicative occurrence counts. -/
private def buildWireStats (rows : Rows p) : Array (Array ℕ) × Array ℕ :=
  let n := rows.numWires
  let (useRows, mulUses, _) :=
    foldIdx rows.rows (Array.replicate n #[], Array.replicate n 0, Array.replicate n 0)
      fun (useRows, mulUses, mark) q j ↦
        let (ws, mark) := wiresOf mark (j + 1) q
        let useRows := ws.foldl (fun arr i ↦ arr.modify i (·.push j)) useRows
        let mulUses :=
          if (Opt.linearForm? q.A q.B q.C).isSome then mulUses
          else
            let addSide (arr : Array ℕ) (a : Coefficients p) :=
              a.foldl (fun arr (i, _) ↦ if i > 0 then arr.modify i (· + 1) else arr) arr
            addSide (addSide mulUses q.A) q.B
        (useRows, mulUses, mark)
  (useRows, mulUses)

/-- Extract a linear-only defining polynomial `(y, P_y)` from row `q`. -/
private def defFromRow? (numInputs : ℕ) (uses : Array (Array ℕ)) (q : NormalQuadratic p) :
    Option (ℕ × Poly4 p × Bool) :=
  match Opt.linearForm? q.A q.B q.C with
  | some L =>
    let Lc := Opt.canonical L
    if Lc.length > inlineCap + 1 then none
    else
      let cands := Lc.filter fun (i, c) ↦
        numInputs < i && c.val != 0 && (uses[i]?.getD #[]).size ≥ 2
      let best := cands.foldl (init := none) fun acc (i, _) ↦
        let u := (uses[i]?.getD #[]).size
        match acc with
        | none => some (i, u)
        | some (_, bu) => if u < bu then some (i, u) else acc
      match best with
      | none => none
      | some (y, _) =>
        let f := Poly4.ofCoeffs Lc
        let k := Poly4.coeffOf [y] f
        if k.val == 0 then none
        else
          let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
          if P.length ≤ inlineCap && !Poly4.mentionsVar y P then some (y, P, true) else none
  | none =>
    if q.A.length * q.B.length > inlineCap then none
    else
      let cands := q.C.filter fun (i, c) ↦
        numInputs < i && c.val != 0 &&
        !(q.A.any (·.1 == i)) && !(q.B.any (·.1 == i)) &&
        (uses[i]?.getD #[]).size ≥ 2
      match cands with
      | (y, _) :: _ =>
        let f := Poly4.ofQuadratic q
        if f.length > inlineCap + 1 then none
        else
          let k := Poly4.coeffOf [y] f
          if k.val == 0 then none
          else
            let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
            if P.length ≤ inlineCap && !Poly4.mentionsVar y P then some (y, P, false) else none
      | [] => none

/-- Extract any linear-only wire definition `(y, P_y)` for boolean propagation, including inputs. -/
private def anyDefFromRow? (q : NormalQuadratic p) : Option (ℕ × Poly4 p) :=
  match Opt.linearForm? q.A q.B q.C with
  | some L =>
    let Lc := Opt.canonical L
    if Lc.length > inlineCap + 1 then none
    else
      let y := Lc.foldl (fun acc (i, c) ↦ if i > 0 && c.val != 0 then max acc i else acc) 0
      if y == 0 then none
      else
        let f := Poly4.ofCoeffs Lc
        let k := Poly4.coeffOf [y] f
        if k.val == 0 then none
        else
          let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
          if P.length ≤ inlineCap && !Poly4.mentionsVar y P then some (y, P) else none
  | none =>
    if q.A.length * q.B.length > inlineCap then none
    else
      let cands := q.C.filter fun (i, c) ↦
        i > 0 && c.val != 0 && !(q.A.any (·.1 == i)) && !(q.B.any (·.1 == i))
      match cands with
      | (y, _) :: _ =>
        let f := Poly4.ofQuadratic q
        if f.length > inlineCap + 1 then none
        else
          let k := Poly4.coeffOf [y] f
          if k.val == 0 then none
          else
            let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
            if P.length ≤ inlineCap && !Poly4.mentionsVar y P then some (y, P) else none
      | [] => none

/-- Discover global boolean certificate and boolean wire flags over `rows`. -/
private def discoverBoolCert (rows : Rows p) (useRows : Array (Array ℕ)) :
    BoolCert p × Array Bool :=
  let n := rows.numWires
  let emptyExcl := Array.replicate rows.rows.size false
  let (cert, isBool, defRows) :=
    foldIdx rows.rows (#[], Array.replicate n false, #[]) fun (cert, isBool, defRows) q r ↦
      -- Check bit row `k * (b - b^2) = 0`.
      let (cert, isBool) :=
        if q.A.length ≤ 2 && q.B.length ≤ 2 && q.C.length ≤ 2 then
          let f := Poly4.ofQuadratic q
          match f with
          | [([b], _), _] =>
            if b > 0 && b < n && !(isBool[b]?.getD false) then
              let step := BoolStep.bitRow r b
              match checkBoolStep rows.rows emptyExcl isBool step with
              | some _ => (cert.push step, isBool.setIfInBounds b true)
              | none => (cert, isBool)
            else (cert, isBool)
          | _ => (cert, isBool)
        else (cert, isBool)
      -- Check `isZero` product row `o * E = 0` paired with a row mentioning `o`.
      let (cert, isBool) :=
        if q.C.isEmpty then
          let flagCands : List ℕ :=
            (match q.A with | [(o, _)] => if o > 0 then [o] else [] | _ => []) ++
            (match q.B with | [(o, _)] => if o > 0 then [o] else [] | _ => [])
          flagCands.foldl (init := (cert, isBool)) fun (cert, isBool) o ↦
            if o ≥ n || isBool[o]?.getD false then (cert, isBool)
            else
              let peers := useRows[o]?.getD #[]
              let found := foldIdx peers none fun found r1 _ ↦
                if found.isSome || r1 == r then found
                else
                  let step := BoolStep.isZeroPair r1 r o
                  match checkBoolStep rows.rows emptyExcl isBool step with
                  | some _ => some step
                  | none => none
              match found with
              | some step => (cert.push step, isBool.setIfInBounds o true)
              | none => (cert, isBool)
        else (cert, isBool)
      let defRows := match anyDefFromRow? q with
        | some (y, P) => defRows.push (r, y, P)
        | none => defRows
      (cert, isBool, defRows)
  -- Propagate derived boolean wires across defining rows.
  let (cert, isBool) := propLoop emptyExcl defRows cert isBool 8
  (cert, isBool)
where
  propLoop (emptyExcl : Array Bool) (defRows : Array (ℕ × ℕ × Poly4 p))
      (cert : BoolCert p) (isBool : Array Bool) : ℕ → BoolCert p × Array Bool
    | 0 => (cert, isBool)
    | fuel + 1 =>
      let (cert, isBool, changed) :=
        foldIdx defRows (cert, isBool, false) fun (cert, isBool, changed) (r, y, P) _ ↦
          if y ≥ isBool.size || isBool[y]?.getD false ||
              !(Poly4.vars P).all (fun v ↦ isBool[v]?.getD false) then (cert, isBool, changed)
          else
            let step := BoolStep.derived r y P
            match checkBoolStep rows.rows emptyExcl isBool step with
            | some _ => (cert.push step, isBool.setIfInBounds y true, true)
            | none => (cert, isBool, changed)
      if changed then propLoop emptyExcl defRows cert isBool fuel else (cert, isBool)

/-- Wire proved boolean by `step`. -/
private def stepWire : BoolStep p → ℕ
  | .bitRow _ b => b
  | .isZeroPair _ _ o => o
  | .derived _ y _ => y

/-- Index `cert` by proved wire keeping the first step for each wire. -/
def buildStepIndex (numWires : ℕ) (cert : BoolCert p) : Array (Option (BoolStep p)) :=
  foldIdx cert (Array.replicate numWires none) fun idx step _ ↦
    let w := stepWire step
    if w < numWires && (idx[w]?.getD none).isNone then idx.setIfInBounds w (some step)
    else idx

/-- Collect the minimal topologically ordered subcertificate for `roots` via `mapRow?`. -/
private def sliceBoolCert (stepIdx : Array (Option (BoolStep p))) (mapRow? : ℕ → Option ℕ)
    (roots : List ℕ) : BoolCert p :=
  go (roots.map (false, ·)) {} #[] (4 * stepIdx.size + 2 * roots.length + 16)
where
  go (stack : List (Bool × ℕ)) (visited : Std.HashSet ℕ) (out : BoolCert p) : ℕ → BoolCert p
    | 0 => out
    | fuel + 1 =>
      match stack with
      | [] => out
      | (true, w) :: rest =>
        match stepIdx[w]?.join with
        | some (.derived r y P) =>
          match mapRow? r with
          | some r' => go rest visited (out.push (.derived r' y P)) fuel
          | none => go rest visited out fuel
        | _ => go rest visited out fuel
      | (false, w) :: rest =>
        if visited.contains w then go rest visited out fuel
        else
          let visited := visited.insert w
          match stepIdx[w]?.join with
          | some (.bitRow r b) =>
            match mapRow? r with
            | some r' => go rest visited (out.push (.bitRow r' b)) fuel
            | none => go rest visited out fuel
          | some (.isZeroPair r1 r2 o) =>
            match mapRow? r1, mapRow? r2 with
            | some r1', some r2' => go rest visited (out.push (.isZeroPair r1' r2' o)) fuel
            | _, _ => go rest visited out fuel
          | some (.derived r _ P) =>
            if (mapRow? r).isSome then
              go ((Poly4.vars P).map (false, ·) ++ (true, w) :: rest) visited out fuel
            else go rest visited out fuel
          | none => go rest visited out fuel

/-- Boolean wires appearing in both `A` and `B`. -/
private def sharedBoolWires (isBool : Array Bool) (A B : Coefficients p) : List ℕ :=
  A.filterMap fun (i, _) ↦ if i > 0 && isBool[i]?.getD false && B.any (·.1 == i) then some i else none

/-- Boolean wires appearing anywhere in row `q`. -/
private def rowBoolWires (isBool : Array Bool) (q : NormalQuadratic p) : List ℕ :=
  (q.A ++ q.B ++ q.C).filterMap fun (i, _) ↦
    if i > 0 && isBool[i]?.getD false then some i else none

/-- Try boolean simplification on row `j` in `st`. -/
def simplifyBoolRowStep (stepIdx : Array (Option (BoolStep p))) (globalBool : Array Bool)
    (acc : InlineState p × Bool) (j : ℕ) : InlineState p × Bool :=
  let (st, changed) := acc
  let cur := st.1.1
  match cur.rows[j]? with
  | none => (st, changed)
  | some q =>
    let shared := sharedBoolWires globalBool q.A q.B
    if q.A.length * q.B.length > maxPoly4Terms || shared.isEmpty then
      (st, changed)
    else
      let miniCert := sliceBoolCert stepIdx (fun r ↦ if r == j then none else some r) shared
      if miniCert.isEmpty then (st, changed)
      else
        let excluded := (Array.replicate cur.rows.size false).setIfInBounds j true
        let B := evalBoolCert cur.numWires cur.rows excluded miniCert
        if (sharedBoolWires B q.A q.B).isEmpty then (st, changed)
        else
          let fRed := Poly4.reduceBool (fun b ↦ B[b]?.getD false) (Poly4.ofQuadratic q)
          match Poly4.toRow? cur.numWires fRed with
          | none => (st, changed)
          | some q' =>
            let becameLin := (Opt.linearForm? q.A q.B q.C).isNone &&
              (Opt.linearForm? q'.A q'.B q'.C).isSome
            if becameLin || Poly4.rowTerms q' < Poly4.rowTerms q then
              let (st, ok) := stepRowRewrite st j miniCert q'
              (st, changed || ok)
            else (st, changed)

/-- Simplify rows in place when boolean idempotence shrinks or linearizes them. -/
def simplifyBoolRows (st : InlineState p) (cert : BoolCert p) (globalBool : Array Bool) :
    InlineState p × Bool :=
  if cert.isEmpty then (st, false)
  else
    let stepIdx := buildStepIndex st.1.1.numWires cert
    foldRange 0 st.1.1.rows.size (st, false) (simplifyBoolRowStep stepIdx globalBool)

/-- Candidate wire to inline in one round. -/
structure InlineCand (p : ℕ) where
  prio : ℕ
  uses : ℕ
  terms : ℕ
  wire : ℕ
  defRow : ℕ
  rhs : Poly4 p

/-- Whether two polynomials share any known boolean wire. -/
private def sharesBoolWire (isBool : Array Bool) (P : Poly4 p) (q : NormalQuadratic p) : Bool :=
  (Poly4.vars P).any fun b ↦ isBool[b]?.getD false && rowMentions b q

/-- Compute candidate replacement rows and certificate when a wire inline passes cost checks. -/
def planWireInline? (cur : Rows p) (stepIdx : Array (Option (BoolStep p))) (globalBool : Array Bool)
    (origToCur : Array (Option ℕ)) (rowTouched : Array Bool) (rows0 : Array ℕ)
    (cand : InlineCand p) (dCur : ℕ) : Option (BoolCert p × Array (ℕ × NormalQuadratic p)) :=
  let useJs := foldIdx rows0 #[] fun out r0 _ ↦
    if r0 == cand.defRow then out
    else match origToCur[r0]?.join with
      | some jCur => out.push jCur
      | none => out
  let rhsBools := (Poly4.vars cand.rhs).filter fun b ↦ globalBool[b]?.getD false
  let roots := foldIdx useJs rhsBools fun acc jCur _ ↦
    match cur.rows[jCur]? with
    | some qj => rowBoolWires globalBool qj ++ acc
    | none => acc
  let miniCert :=
    if roots.isEmpty then #[]
    else
      sliceBoolCert stepIdx (fun r0 ↦
        if rowTouched[r0]?.getD true then none
        else match origToCur[r0]?.join with
          | some rCur =>
            if rCur == dCur || foldIdx useJs false (fun hit u _ ↦ hit || u == rCur) then none
            else some rCur
          | none => none) roots
  let B :=
    if miniCert.isEmpty then #[]
    else
      let excluded := foldIdx useJs
        ((Array.replicate cur.rows.size false).setIfInBounds dCur true)
        fun ex jCur _ ↦ ex.setIfInBounds jCur true
      evalBoolCert cur.numWires cur.rows excluded miniCert
  let isBool (b : ℕ) : Bool := B[b]?.getD false
  let dTerms := match cur.rows[dCur]? with | some qd => Poly4.rowTerms qd | none => 0
  let (okAll, repls, oldTerms, newTerms, droppedQuad) :=
    foldIdx useJs (true, #[], dTerms, 0, false)
      fun (ok, repls, oldT, newT, dQuad) jCur _ ↦
        if !ok then (false, repls, oldT, newT, dQuad)
        else
          match cur.rows[jCur]? with
          | none => (false, repls, oldT, newT, dQuad)
          | some qj =>
            if qj.A.length * qj.B.length > maxPoly4Terms then
              (false, repls, oldT, newT, dQuad)
            else
              match Poly4.substVar? cand.wire cand.rhs (Poly4.ofQuadratic qj) with
              | none => (false, repls, oldT, newT, dQuad)
              | some subF =>
                let redF := Poly4.reduceBool isBool subF
                match Poly4.toRow? cur.numWires redF with
                | none => (false, repls, oldT, newT, dQuad)
                | some q' =>
                  if rowMentions cand.wire q' then (false, repls, oldT, newT, dQuad)
                  else
                    let wasQuad := (Opt.linearForm? qj.A qj.B qj.C).isNone
                    let nowLin := (Opt.linearForm? q'.A q'.B q'.C).isSome
                    (true, repls.push (jCur, q'), oldT + Poly4.rowTerms qj,
                      newT + Poly4.rowTerms q', dQuad || (wasQuad && nowLin))
  let accept := okAll && (
    newTerms ≤ oldTerms ||
    (useJs.size == 1 && newTerms ≤ 64) ||
    (droppedQuad && newTerms ≤ oldTerms + 16))
  if accept then some (miniCert, repls) else none

/-- Try committing one candidate wire inline and update row-tracking arrays on commit. -/
def inlineCandStep (stepIdx : Array (Option (BoolStep p))) (globalBool : Array Bool)
    (useRows : Array (Array ℕ)) (acc : InlineState p × Array (Option ℕ) × Array Bool × Bool)
    (cand : InlineCand p) : InlineState p × Array (Option ℕ) × Array Bool × Bool :=
  let (st, origToCur, rowTouched, changed) := acc
  let rows0 := useRows[cand.wire]?.getD #[]
  let anyTouched :=
    rowTouched[cand.defRow]?.getD true ||
    foldIdx rows0 false fun bad r0 _ ↦ bad || rowTouched[r0]?.getD true
  if anyTouched then (st, origToCur, rowTouched, changed)
  else
    match origToCur[cand.defRow]?.join with
    | none => (st, origToCur, rowTouched, changed)
    | some dCur =>
      match planWireInline? st.1.1 stepIdx globalBool origToCur rowTouched rows0 cand dCur with
      | none => (st, origToCur, rowTouched, changed)
      | some (certCur, repls) =>
        let (st, committed) := stepWireInline st cand.wire dCur cand.rhs certCur repls
        if !committed then (st, origToCur, rowTouched, changed)
        else
          let rowTouched := rowTouched.setIfInBounds cand.defRow true
          let rowTouched := foldIdx rows0 rowTouched fun rt r0 _ ↦
            rt.setIfInBounds r0 true
          let origToCur := mapLoop origToCur fun opt ↦
            match opt with
            | none => none
            | some r => if r == dCur then none else if r < dCur then some r else some (r - 1)
          (st, origToCur, rowTouched, true)

/-- Commit row-disjoint linear and quadratic wire inlines for one round. -/
def inlineWiresRound (st : InlineState p) (cert : BoolCert p) (globalBool : Array Bool)
    (useRows : Array (Array ℕ)) (mulUses : Array ℕ) : InlineState p × Bool :=
  let startRows := st.1.1
  let m := startRows.rows.size
  let stepIdx := buildStepIndex startRows.numWires cert
  let cands := foldIdx startRows.rows ([] : List (InlineCand p)) fun acc q d ↦
    match defFromRow? startRows.numInputs useRows q with
    | none => acc
    | some (y, P, isLin) =>
      let u := (useRows[y]?.getD #[]).size
      let mu := mulUses[y]?.getD 0
      if isLin then
        if u ≤ 16 then ⟨0, u, P.length, y, d, P⟩ :: acc else acc
      else if u == 2 then
        let prio := if mu == 0 then 1 else 2
        ⟨prio, u, P.length, y, d, P⟩ :: acc
      else if u ≤ 6 then
        let ok := mu == 0 || foldIdx (useRows[y]?.getD #[]) false fun found j _ ↦
          found || (j != d && match startRows.rows[j]? with
            | some qj => sharesBoolWire globalBool P qj
            | none => false)
        if ok then
          let prio := if mu == 0 then 3 else 4
          ⟨prio, u, P.length, y, d, P⟩ :: acc
        else acc
      else acc
  let sorted := cands.mergeSort fun a b ↦
    a.prio < b.prio ||
    (a.prio == b.prio && (a.uses < b.uses || (a.uses == b.uses && a.terms ≤ b.terms)))
  let origToCur : Array (Option ℕ) := Array.ofFn fun i : Fin m ↦ some i.val
  let rowTouched : Array Bool := Array.replicate m false
  let (st, _, _, changed) :=
    sorted.foldl (inlineCandStep stepIdx globalBool useRows) (st, origToCur, rowTouched, false)
  (st, changed)

/-- Run one full round of boolean discovery, row simplification and wire inlining. -/
def runRound (st : InlineState p) : InlineState p × Bool :=
  let (useRows, mulUses) := buildWireStats st.1.1
  let (cert, globalBool) := discoverBoolCert st.1.1 useRows
  let (st, c1) := simplifyBoolRows st cert globalBool
  let (useRows, mulUses) := if c1 then buildWireStats st.1.1 else (useRows, mulUses)
  let (cert, globalBool) := if c1 then discoverBoolCert st.1.1 useRows else (cert, globalBool)
  let (st, c2) := inlineWiresRound st cert globalBool useRows mulUses
  (st, c1 || c2)

/-- Run up to `rounds` post-lowering inline rounds, returning rows, origin and inline log. -/
def runWithLog (rows : Rows p) : InlineState p :=
  go rounds ((rows, .id), #[])
where
  go : ℕ → InlineState p → InlineState p
    | 0, st => st
    | n + 1, st =>
      let (st, changed) := runRound st
      if changed then go n st else st

/-- Post-lowering boolean reduction and wire inlining pass on `rows`. -/
def runRows (rows : Rows p) : Rows p × RowsOrigin :=
  (runWithLog rows).1

/-- Witness back map reconstructing inlined wires from an output witness. -/
def back (rows : Rows p) (w : ℕ → ZMod p) : ℕ → ZMod p :=
  applyBack (runWithLog rows).2 w

end Clap.Opt.Inline
