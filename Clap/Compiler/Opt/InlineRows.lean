import Clap.Compiler.Opt.Poly4

/-!
# Post-lowering boolean and mutual-exclusion reduction and wire inlining

Simplifies lowered rows using anchor-safe fact certificates and verified single-wire inlining.
-/

namespace Clap.Opt.Inline

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- One justified boolean or pairwise mutual-exclusion fact over a row array. -/
inductive FactStep (p : ℕ) where
  | bitRow (row : ℕ) (wire : ℕ)
  | isZeroPair (row1 row2 : ℕ) (flag : ℕ)
  | derived (row : ℕ) (wire : ℕ) (rhs : Poly4 p)
  | zeroProd (row : ℕ) (u v : ℕ)
  | offsetExcl (row1 row2 : ℕ) (u v : ℕ)
  | derivedExcl (row : ℕ) (y v : ℕ) (rhs : Poly4 p)
  deriving Repr

/-- Sequence of boolean and mutual-exclusion justification steps. -/
abbrev FactCert (p : ℕ) := Array (FactStep p)

/-- Alias for a single certificate step. -/
abbrev BoolStep := FactStep

/-- Alias for a certificate array. -/
abbrev BoolCert := FactCert

/-- Set of unordered wire pairs stored as `(min u v, max u v)`. -/
abbrev ExclPairs := Std.HashSet (ℕ × ℕ)

/-- Canonical ordered wire pair `(min u v, max u v)`. -/
def normPair (u v : ℕ) : ℕ × ℕ :=
  if u ≤ v then (u, v) else (v, u)

/-- Whether `(u, v)` is marked mutually exclusive in `excl`. -/
def hasExclPair (excl : ExclPairs) (u v : ℕ) : Bool :=
  u != v && excl.contains (normPair u v)

/-- Insert symmetric mutual-exclusion pair `(u, v)` into `excl`. -/
def insertExclPair (excl : ExclPairs) (u v : ℕ) : ExclPairs :=
  if u == v then excl else excl.insert (normPair u v)

/-- Maximum quadratic defining polynomial term count eligible for inlining. -/
def inlineCap : ℕ := 16

/-- Maximum post-lowering optimization rounds. -/
def rounds : ℕ := 64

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

/-- Extract normalized offset factor `(E_norm, δ, k)` for `o` dividing row `q`. -/
def extractOffsetFactor (q : NormalQuadratic p) (o : ℕ) :
    Option (Poly4 p × ZMod p × ZMod p) :=
  let _ : Mul (ZMod p) := inferInstance
  let raw? : Option (Poly4 p × ZMod p) :=
    if q.C.isEmpty then
      match q.A, q.B with
      | [(w, c)], b =>
        if w == o && c.val != 0 then some (Poly4.ofCoeffs b, c)
        else
          match b with
          | [(w2, c2)] => if w2 == o && c2.val != 0 then some (Poly4.ofCoeffs q.A, c2) else none
          | _ => none
      | a, [(w, c)] =>
        if w == o && c.val != 0 then some (Poly4.ofCoeffs a, c) else none
      | _, _ => none
    else none
  let raw? :=
    match raw? with
    | some res => some res
    | none =>
      if q.A.length * q.B.length > maxPoly4Terms then none
      else
        let f := Poly4.ofQuadratic q
        if !f.isEmpty && f.all (fun (m, _) ↦ m.contains o) then
          some (Poly4.canonical (f.map fun (m, c) ↦ (m.erase o, c)), 1)
        else none
  match raw? with
  | none => none
  | some (EFull, scale0) =>
    let c₀ := Poly4.coeffOf [] EFull
    let EHom := Poly4.sub EFull (Poly4.const c₀)
    match EHom with
    | [] => none
    | (_, lead) :: _ =>
      if lead.val == 0 then none
      else
        let invLead := Opt.inv lead
        let ENorm := Poly4.scale invLead EHom
        let δ := invLead * c₀
        some (ENorm, δ, scale0 * lead)

/-- Extract candidate `(E, δ₁, δ₂, k₁, k₂)` witnessing that `q1` and `q2` force `u * v = 0`. -/
def extractOffsetExclWitness (q1 q2 : NormalQuadratic p) (u v : ℕ) :
    Option (Poly4 p × ZMod p × ZMod p × ZMod p × ZMod p) :=
  match extractOffsetFactor q1 u, extractOffsetFactor q2 v with
  | some (E1, δ₁, k₁), some (_, δ₂, k₂) => some (E1, δ₁, δ₂, k₁, k₂)
  | _, _ => none

/-- Outcome of validating one `FactStep`. -/
inductive VerifiedFact where
  | bool (wire : ℕ)
  | excl (u v : ℕ)
  deriving BEq

/-- Validate one `FactStep` against non-excluded rows and prior verified facts. -/
def checkFactStep (numWires : ℕ) (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (isBool : Array Bool) (excl : ExclPairs) (step : FactStep p) : Option VerifiedFact :=
  let bFn (b : ℕ) : Bool := isBool[b]?.getD false
  let eFn (u v : ℕ) : Bool := hasExclPair excl u v
  match step with
  | .bitRow r b =>
    if !(0 < b && b < numWires) then none
    else
      match rowAllowed rows excluded r with
      | none => none
      | some q =>
        let f := Poly4.ofQuadratic q
        let k := Poly4.coeffOf [b] f
        if k.val != 0 &&
            (Poly4.sub f (Poly4.scale k
              (Poly4.sub (Poly4.var b) (Poly4.mulRaw (Poly4.var b) (Poly4.var b))))).isEmpty then
          some (.bool b)
        else none
  | .isZeroPair r1 r2 o =>
    if !(0 < o && o < numWires) then none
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
            some (.bool o)
          else none
        | none => none
      | _, _ => none
  | .derived r y P =>
    if !(0 < y && y < numWires && !Poly4.mentionsVar y P) then none
    else
      match rowAllowed rows excluded r with
      | none => none
      | some q =>
        let f := Poly4.ofQuadratic q
        let k := Poly4.coeffOf [y] f
        if k.val != 0 &&
            (Poly4.sub f (Poly4.scale k (Poly4.sub (Poly4.var y) P))).isEmpty &&
            (Poly4.reduceEnv bFn eFn (Poly4.sub (Poly4.mulRaw P P) P)).isEmpty then
          some (.bool y)
        else none
  | .zeroProd r u v =>
    if !(0 < u && u < numWires && 0 < v && v < numWires && u != v) then none
    else
      match rowAllowed rows excluded r with
      | none => none
      | some q =>
        if q.A.length * q.B.length > maxPoly4Terms then none
        else
          let f := Poly4.ofQuadratic q
          let m := if u ≤ v then [u, v] else [v, u]
          let k := Poly4.coeffOf m f
          if k.val != 0 &&
              (Poly4.sub f (Poly4.scale k (Poly4.mulRaw (Poly4.var u) (Poly4.var v)))).isEmpty then
            some (.excl u v)
          else none
  | .offsetExcl r1 r2 u v =>
    if !(0 < u && u < numWires && 0 < v && v < numWires && u != v) then none
    else
      match rowAllowed rows excluded r1, rowAllowed rows excluded r2 with
      | some q1, some q2 =>
        if q1.A.length * q1.B.length > maxPoly4Terms ||
            q2.A.length * q2.B.length > maxPoly4Terms then none
        else
          match extractOffsetExclWitness q1 q2 u v with
          | some (E, δ1, δ2, k1, k2) =>
            if k1.val != 0 && k2.val != 0 && δ1.val != δ2.val &&
                (Poly4.coeffOf [] E).val == 0 &&
                (Poly4.sub (Poly4.ofQuadratic q1)
                  (Poly4.scale k1 (Poly4.mulRaw (Poly4.var u) (Poly4.add E (Poly4.const δ1))))).isEmpty &&
                (Poly4.sub (Poly4.ofQuadratic q2)
                  (Poly4.scale k2 (Poly4.mulRaw (Poly4.var v) (Poly4.add E (Poly4.const δ2))))).isEmpty then
              some (.excl u v)
            else none
          | none => none
      | _, _ => none
  | .derivedExcl r y v P =>
    if !(0 < y && y < numWires && 0 < v && v < numWires && y != v && !Poly4.mentionsVar y P) then
      none
    else
      match rowAllowed rows excluded r with
      | none => none
      | some q =>
        if q.A.length * q.B.length > maxPoly4Terms then none
        else
          let f := Poly4.ofQuadratic q
          let k := Poly4.coeffOf [y] f
          if k.val != 0 &&
              (Poly4.sub f (Poly4.scale k (Poly4.sub (Poly4.var y) P))).isEmpty &&
              (Poly4.reduceEnv bFn eFn (Poly4.mulRaw P (Poly4.var v))).isEmpty then
            some (.excl y v)
          else none

/-- Evaluate `cert` over non-excluded rows, skipping invalid steps. -/
def evalFactCert (numWires : ℕ) (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (cert : FactCert p) : Array Bool × ExclPairs :=
  foldIdx cert (Array.replicate numWires false, ({} : ExclPairs)) fun (isBool, excl) step _ ↦
    match checkFactStep numWires rows excluded isBool excl step with
    | some (.bool b) => (isBool.setIfInBounds b true, excl)
    | some (.excl u v) => (isBool, insertExclPair excl u v)
    | none => (isBool, excl)

/-- Whether row `q` mentions wire `y` in any side. -/
def rowMentions (y : ℕ) (q : NormalQuadratic p) : Bool :=
  q.A.any (·.1 == y) || q.B.any (·.1 == y) || q.C.any (·.1 == y)

/-- Verified in-place replacement of row `j` by `q'` justified by `cert` excluding `j`. -/
def applyRowRewrite (rows : Rows p) (j : ℕ) (cert : FactCert p) (q' : NormalQuadratic p) :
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
      let (B, E) := evalFactCert rows.numWires rows.rows excluded cert
      let isBool (b : ℕ) : Bool := B[b]?.getD false
      let isExcl (u v : ℕ) : Bool := hasExclPair E u v
      if (Poly4.reduceEnv isBool isExcl
          (Poly4.sub (Poly4.ofQuadratic q') (Poly4.ofQuadratic qj))).isEmpty then
        some ({ rows with rows := rows.rows.setIfInBounds j q' }, .id)
      else none

/-- Verified single-wire inline of `y` defined by row `d` via `P_y`, dropping row `d`. -/
def applyWireInline (rows : Rows p) (y d : ℕ) (P_y : Poly4 p) (cert : FactCert p)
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
          let (B, E) := evalFactCert rows.numWires rows.rows excluded cert
          let isBool (b : ℕ) : Bool := B[b]?.getD false
          let isExcl (u v : ℕ) : Bool := hasExclPair E u v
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
                  (Poly4.reduceEnv isBool isExcl
                    (Poly4.sub (Poly4.ofQuadratic q') subF)).isEmpty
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
def stepRowRewrite (st : InlineState p) (j : ℕ) (cert : FactCert p) (q' : NormalQuadratic p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyRowRewrite cur j cert q' with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified wire inline to `st`, logging `(y, P_y)` on commit. -/
def stepWireInline (st : InlineState p) (y d : ℕ) (P_y : Poly4 p) (cert : FactCert p)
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

/-- Node in the global fact dependency graph. -/
private inductive FactNode where
  | bool (w : ℕ)
  | excl (u v : ℕ)
  deriving BEq, Hashable

/-- Indexed global boolean and mutual-exclusion facts over the start-of-round rows. -/
structure FactIndex (p : ℕ) where
  numWires : ℕ
  hasAnyFact : Bool
  bools : Array Bool
  boolSteps : Array (Option (FactStep p × List FactNode))
  wireGroups : Array (List (ℕ × ZMod p × ℕ))
  groupMembers : Array (List (ℕ × ZMod p))
  exclSteps : Std.HashMap (ℕ × ℕ) (FactStep p × List FactNode)
  adj : Array (List ℕ)

/-- Query whether wires `u` and `v` are mutually exclusive in `idx`. -/
def FactIndex.queryExcl (idx : FactIndex p) (u v : ℕ) : Bool :=
  if u == 0 || v == 0 || u == v then false
  else if idx.exclSteps.contains (normPair u v) then true
  else
    let gu := idx.wireGroups[u]?.getD []
    let gv := idx.wireGroups[v]?.getD []
    gu.any fun (gid1, d1, _) ↦ gv.any fun (gid2, d2, _) ↦ gid1 == gid2 && d1.val != d2.val

/-- Collect co-occurring excluded pairs and repeated boolean wires present in `f`. -/
private def polyFactRoots (bools : Array Bool) (queryExcl : ℕ → ℕ → Bool) (f : Poly4 p) :
    List FactNode :=
  let raw := f.foldl (init := ([] : List FactNode)) fun acc (m, _) ↦
    addMonom acc m
  raw.eraseDups
where
  addPairs (u : ℕ) (acc : List FactNode) : Monom → List FactNode
    | [] => acc
    | v :: rest =>
      let acc :=
        if u == v then
          if bools[u]?.getD false then .bool u :: acc else acc
        else if queryExcl u v then
          let (a, b) := normPair u v
          .excl a b :: acc
        else acc
      addPairs u acc rest
  addMonom (acc : List FactNode) : Monom → List FactNode
    | [] => acc
    | u :: rest => addMonom (addPairs u acc rest) rest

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

/-- Extract candidate linear-only defining polynomials `(y, P_y, isLin)` from row `q`. -/
private def defsFromRow (numInputs : ℕ) (uses : Array (Array ℕ)) (q : NormalQuadratic p) :
    List (ℕ × Poly4 p × Bool) :=
  match Opt.linearForm? q.A q.B q.C with
  | some L =>
    let Lc := Opt.canonical L
    if Lc.length > 65 then []
    else
      let pLen := Lc.length - 1
      let cands := Lc.filter fun (i, c) ↦
        let u := (uses[i]?.getD #[]).size
        numInputs < i && c.val != 0 && u ≥ 2 && (u - 1) * pLen ≤ 128
      let best := cands.foldl (init := none) fun acc (i, _) ↦
        let u := (uses[i]?.getD #[]).size
        match acc with
        | none => some (i, u)
        | some (_, bu) => if u ≤ bu then some (i, u) else acc
      let maxCand := cands.foldl (init := (0 : ℕ)) fun acc (i, _) ↦ max acc i
      let ys : List ℕ :=
        match best with
        | none => []
        | some (yBest, _) =>
          if maxCand > 0 && maxCand != yBest then [yBest, maxCand] else [yBest]
      let f := Poly4.ofCoeffs Lc
      ys.filterMap fun y ↦
        let k := Poly4.coeffOf [y] f
        if k.val == 0 then none
        else
          let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
          let u := (uses[y]?.getD #[]).size
          if P.length ≤ 64 && (u - 1) * P.length ≤ 128 && !Poly4.mentionsVar y P then
            some (y, P, true)
          else none
  | none =>
    if q.A.length * q.B.length > inlineCap then []
    else
      let cands := q.C.filter fun (i, c) ↦
        numInputs < i && c.val != 0 &&
        !(q.A.any (·.1 == i)) && !(q.B.any (·.1 == i)) &&
        (uses[i]?.getD #[]).size ≥ 2
      match cands with
      | (y, _) :: _ =>
        let f := Poly4.ofQuadratic q
        if f.length > inlineCap + 1 then []
        else
          let k := Poly4.coeffOf [y] f
          if k.val == 0 then []
          else
            let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
            if P.length ≤ inlineCap && !Poly4.mentionsVar y P then [(y, P, false)] else []
      | [] => []

/-- Extract any linear-only wire definition `(y, P_y)` for fact propagation, including inputs. -/
private def anyDefFromRow? (q : NormalQuadratic p) : Option (ℕ × Poly4 p) :=
  match Opt.linearForm? q.A q.B q.C with
  | some L =>
    let Lc := Opt.canonical L
    if Lc.length > 65 then none
    else
      let y := Lc.foldl (fun acc (i, c) ↦ if i > 0 && c.val != 0 then max acc i else acc) 0
      if y == 0 then none
      else
        let f := Poly4.ofCoeffs Lc
        let k := Poly4.coeffOf [y] f
        if k.val == 0 then none
        else
          let P := Poly4.scale (-(Opt.inv k)) (Poly4.sub f (Poly4.scale k (Poly4.var y)))
          if P.length ≤ 64 && !Poly4.mentionsVar y P then some (y, P) else none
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

/-- Whether `P` is a unit linear combination of wires with optional unit constant. -/
private def isUnitLinear (P : Poly4 p) : Bool :=
  P.all fun (m, c) ↦
    match m with
    | [] => c.val == 1
    | [_] => c.val == 1 || c.val + 1 == p
    | _ => false

/-- Discover global boolean and mutual-exclusion facts indexed for fast slicing. -/
private def discoverFacts (rows : Rows p) (useRows : Array (Array ℕ)) : FactIndex p :=
  let n := rows.numWires
  let emptyExcl := Array.replicate rows.rows.size false
  let emptyPairs : ExclPairs := {}
  let initBoolSteps : Array (Option (FactStep p × List FactNode)) := Array.replicate n none
  let initWireGroups : Array (List (ℕ × ZMod p × ℕ)) := Array.replicate n []
  let initAdj : Array (List ℕ) := Array.replicate n []
  let (bools, boolSteps, groupIds, groupMembers, wireGroups, exclSteps, adj,
      hasBool, hasGroupPair, defRows) :=
    foldIdx rows.rows
      (Array.replicate n false, initBoolSteps, ({} : Std.HashMap (Poly4 p) ℕ),
        (#[] : Array (List (ℕ × ZMod p))), initWireGroups,
        ({} : Std.HashMap (ℕ × ℕ) (FactStep p × List FactNode)), initAdj,
        false, false, (#[] : Array (ℕ × ℕ × Poly4 p)))
      fun (bools, boolSteps, groupIds, groupMembers, wireGroups, exclSteps, adj,
          hasBool, hasGroupPair, defRows) q r ↦
        -- Check bit row `k * (b - b^2) = 0`.
        let (bools, boolSteps, hasBool) :=
          if q.A.length ≤ 2 && q.B.length ≤ 2 && q.C.length ≤ 2 then
            let f := Poly4.ofQuadratic q
            match f with
            | [([b], _), _] =>
              if b > 0 && b < n && !(bools[b]?.getD false) then
                let step := FactStep.bitRow r b
                match checkFactStep n rows.rows emptyExcl bools emptyPairs step with
                | some (.bool _) =>
                  (bools.setIfInBounds b true, boolSteps.setIfInBounds b (some (step, [])), true)
                | _ => (bools, boolSteps, hasBool)
              else (bools, boolSteps, hasBool)
            | _ => (bools, boolSteps, hasBool)
          else (bools, boolSteps, hasBool)
        -- Check `isZero` product row `o * E = 0` paired with a row mentioning `o`.
        let (bools, boolSteps, hasBool) :=
          if q.C.isEmpty then
            let flagCands : List ℕ :=
              (match q.A with | [(o, _)] => if o > 0 then [o] else [] | _ => []) ++
              (match q.B with | [(o, _)] => if o > 0 then [o] else [] | _ => [])
            flagCands.foldl (init := (bools, boolSteps, hasBool))
              fun (bools, boolSteps, hasBool) o ↦
                if o ≥ n || bools[o]?.getD false then (bools, boolSteps, hasBool)
                else
                  let peers := useRows[o]?.getD #[]
                  let found := foldIdx peers none fun found r1 _ ↦
                    if found.isSome || r1 == r then found
                    else
                      let step := FactStep.isZeroPair r1 r o
                      match checkFactStep n rows.rows emptyExcl bools emptyPairs step with
                      | some (.bool _) => some step
                      | _ => none
                  match found with
                  | some step =>
                    (bools.setIfInBounds o true, boolSteps.setIfInBounds o (some (step, [])), true)
                  | none => (bools, boolSteps, hasBool)
          else (bools, boolSteps, hasBool)
        -- Check direct zero-product row `k * u * v = 0`.
        let (exclSteps, adj) :=
          let zpCand? : Option (ℕ × ℕ) :=
            if q.C.isEmpty then
              match q.A, q.B with
              | [(u, _)], [(v, _)] =>
                if 0 < u && u < n && 0 < v && v < n && u != v then some (u, v) else none
              | _, _ => none
            else if q.A.length ≤ 2 && q.B.length ≤ 2 && q.C.length ≤ 2 then
              match Poly4.ofQuadratic q with
              | [([u, v], _)] =>
                if 0 < u && u < n && 0 < v && v < n && u != v then some (u, v) else none
              | _ => none
            else none
          match zpCand? with
          | none => (exclSteps, adj)
          | some (u, v) =>
            let key := normPair u v
            if exclSteps.contains key then (exclSteps, adj)
            else
              let step := FactStep.zeroProd r key.1 key.2
              match checkFactStep n rows.rows emptyExcl bools emptyPairs step with
              | some (.excl _ _) =>
                let exclSteps := exclSteps.insert key (step, [])
                let adj := (adj.modify key.1 (key.2 :: ·)).modify key.2 (key.1 :: ·)
                (exclSteps, adj)
              | _ => (exclSteps, adj)
        -- Collect normalized offset zero-product factorizations for row `r`.
        let (groupIds, groupMembers, wireGroups, hasGroupPair) :=
          if q.A.length * q.B.length > maxPoly4Terms then
            (groupIds, groupMembers, wireGroups, hasGroupPair)
          else
            let oCands : List ℕ :=
              if q.C.isEmpty then
                let aC := match q.A with | [(o, _)] => if 0 < o && o < n then [o] else [] | _ => []
                let bC := match q.B with | [(o, _)] => if 0 < o && o < n then [o] else [] | _ => []
                (aC ++ bC).eraseDups
              else if q.A.length ≤ 2 && q.B.length ≤ 2 && q.C.length ≤ 3 then
                match Poly4.ofQuadratic q with
                | (m₀, _) :: _ => (m₀.eraseDups).filter fun o ↦ 0 < o && o < n
                | [] => []
              else []
            oCands.foldl (init := (groupIds, groupMembers, wireGroups, hasGroupPair))
              fun (groupIds, groupMembers, wireGroups, hasGroupPair) o ↦
                match extractOffsetFactor q o with
                | none => (groupIds, groupMembers, wireGroups, hasGroupPair)
                | some (ENorm, δ, k) =>
                  if k.val == 0 || ENorm.isEmpty || (Poly4.coeffOf [] ENorm).val != 0 then
                    (groupIds, groupMembers, wireGroups, hasGroupPair)
                  else if !(Poly4.sub (Poly4.ofQuadratic q)
                      (Poly4.scale k (Poly4.mulRaw (Poly4.var o)
                        (Poly4.add ENorm (Poly4.const δ))))).isEmpty then
                    (groupIds, groupMembers, wireGroups, hasGroupPair)
                  else
                    let (gid, groupIds, groupMembers) :=
                      match groupIds[ENorm]? with
                      | some gid => (gid, groupIds, groupMembers)
                      | none =>
                        let gid := groupMembers.size
                        (gid, groupIds.insert ENorm gid, groupMembers.push [])
                    let cur := wireGroups[o]?.getD []
                    if cur.any (fun (g, d, _) ↦ g == gid && d.val == δ.val) then
                      (groupIds, groupMembers, wireGroups, hasGroupPair)
                    else
                      let wireGroups := wireGroups.modify o ((gid, δ, r) :: ·)
                      let members := groupMembers[gid]?.getD []
                      let hasGroupPair :=
                        hasGroupPair || members.any (fun (o', d') ↦ o' != o && d'.val != δ.val)
                      let groupMembers :=
                        if members.length < 64 then groupMembers.modify gid ((o, δ) :: ·)
                        else groupMembers
                      (groupIds, groupMembers, wireGroups, hasGroupPair)
        let defRows := match anyDefFromRow? q with
          | some (y, P) => defRows.push (r, y, P)
          | none => defRows
        (bools, boolSteps, groupIds, groupMembers, wireGroups, exclSteps, adj,
          hasBool, hasGroupPair, defRows)
  let _ := groupIds
  let (bools, boolSteps, exclSteps, adj, hasBool) :=
    propLoop n rows.rows wireGroups groupMembers defRows bools boolSteps exclSteps adj hasBool 8
  let hasAnyFact := hasBool || hasGroupPair || !exclSteps.isEmpty
  ⟨n, hasAnyFact, bools, boolSteps, wireGroups, groupMembers, exclSteps, adj⟩
where
  queryLocal (wireGroups : Array (List (ℕ × ZMod p × ℕ)))
      (exclSteps : Std.HashMap (ℕ × ℕ) (FactStep p × List FactNode)) (u v : ℕ) : Bool :=
    if u == 0 || v == 0 || u == v then false
    else if exclSteps.contains (normPair u v) then true
    else
      let gu := wireGroups[u]?.getD []
      let gv := wireGroups[v]?.getD []
      gu.any fun (gid1, d1, _) ↦ gv.any fun (gid2, d2, _) ↦ gid1 == gid2 && d1.val != d2.val
  propLoop (n : ℕ) (rowArr : Array (NormalQuadratic p))
      (wireGroups : Array (List (ℕ × ZMod p × ℕ)))
      (groupMembers : Array (List (ℕ × ZMod p)))
      (defRows : Array (ℕ × ℕ × Poly4 p))
      (bools : Array Bool)
      (boolSteps : Array (Option (FactStep p × List FactNode)))
      (exclSteps : Std.HashMap (ℕ × ℕ) (FactStep p × List FactNode))
      (adj : Array (List ℕ)) (hasBool : Bool) :
      ℕ → Array Bool × Array (Option (FactStep p × List FactNode)) ×
        Std.HashMap (ℕ × ℕ) (FactStep p × List FactNode) × Array (List ℕ) × Bool
    | 0 => (bools, boolSteps, exclSteps, adj, hasBool)
    | fuel + 1 =>
      let (bools, boolSteps, exclSteps, adj, hasBool, changed) :=
        foldIdx defRows (bools, boolSteps, exclSteps, adj, hasBool, false)
          fun (bools, boolSteps, exclSteps, adj, hasBool, changed) (r, y, P) _ ↦
            if y == 0 || y ≥ n || Poly4.mentionsVar y P then
              (bools, boolSteps, exclSteps, adj, hasBool, changed)
            else if !(P.length ≤ 16 || isUnitLinear P) then
              (bools, boolSteps, exclSteps, adj, hasBool, changed)
            else
              let validRow :=
                match rowArr[r]? with
                | none => false
                | some q =>
                  if q.A.length * q.B.length > maxPoly4Terms then false
                  else
                    let f := Poly4.ofQuadratic q
                    let k := Poly4.coeffOf [y] f
                    k.val != 0 &&
                    (Poly4.sub f (Poly4.scale k (Poly4.sub (Poly4.var y) P))).isEmpty
              if !validRow then (bools, boolSteps, exclSteps, adj, hasBool, changed)
              else
                let bFn (b : ℕ) : Bool := bools[b]?.getD false
                let eFn := queryLocal wireGroups exclSteps
                let (bools, boolSteps, hasBool, changed) :=
                  if !(bools[y]?.getD false) && (Poly4.vars P).all bFn then
                    let g := Poly4.sub (Poly4.mulRaw P P) P
                    if (Poly4.reduceEnv bFn eFn g).isEmpty then
                      let deps := polyFactRoots bools eFn g
                      (bools.setIfInBounds y true,
                        boolSteps.setIfInBounds y (some (.derived r y P, deps)), true, true)
                    else (bools, boolSteps, hasBool, changed)
                  else (bools, boolSteps, hasBool, changed)
                let bFn' (b : ℕ) : Bool := bools[b]?.getD false
                let pVars := Poly4.vars P
                let fromAdj := pVars.flatMap fun u ↦ adj[u]?.getD []
                let fromGroups := pVars.flatMap fun u ↦
                  (wireGroups[u]?.getD []).flatMap fun (gid, du, _) ↦
                    (groupMembers[gid]?.getD []).filterMap fun (v, dv) ↦
                      if dv.val != du.val then some v else none
                let cands := ((pVars ++ fromAdj ++ fromGroups).filter
                  fun v ↦ 0 < v && v < n && v != y).eraseDups
                let (exclSteps, adj, changed) :=
                  cands.foldl (init := (exclSteps, adj, changed))
                    fun (exclSteps, adj, changed) v ↦
                      let eCur := queryLocal wireGroups exclSteps
                      if eCur y v then (exclSteps, adj, changed)
                      else
                        let pv := Poly4.mulRaw P (Poly4.var v)
                        if (Poly4.reduceEnv bFn' eCur pv).isEmpty then
                          let deps := polyFactRoots bools eCur pv
                          let key := normPair y v
                          let exclSteps := exclSteps.insert key (.derivedExcl r y v P, deps)
                          let adj := (adj.modify key.1 (key.2 :: ·)).modify key.2 (key.1 :: ·)
                          (exclSteps, adj, true)
                        else (exclSteps, adj, changed)
                (bools, boolSteps, exclSteps, adj, hasBool, changed)
      if changed then
        propLoop n rowArr wireGroups groupMembers defRows bools boolSteps exclSteps adj hasBool fuel
      else (bools, boolSteps, exclSteps, adj, hasBool)

/-- Find a non-excluded offset-exclusion witness `(r1', r2')` for `(u, v)`. -/
private def findOffsetRows (idx : FactIndex p) (mapRow? : ℕ → Option ℕ) (u v : ℕ) :
    Option (ℕ × ℕ) :=
  let gu := idx.wireGroups[u]?.getD []
  let gv := idx.wireGroups[v]?.getD []
  gu.findSome? fun (gid1, d1, r1) ↦
    match mapRow? r1 with
    | none => none
    | some r1' =>
      gv.findSome? fun (gid2, d2, r2) ↦
        if gid1 == gid2 && d1.val != d2.val then
          match mapRow? r2 with
          | some r2' => some (r1', r2')
          | none => none
        else none

/-- Collect the minimal topologically ordered subcertificate for `roots` via `mapRow?`. -/
private def sliceFactCert (idx : FactIndex p) (mapRow? : ℕ → Option ℕ)
    (roots : List FactNode) : FactCert p :=
  let fuel := 8 * (idx.numWires + idx.exclSteps.size + roots.length) + 32
  go (roots.map (false, ·)) {} #[] fuel
where
  go (stack : List (Bool × FactNode)) (visited : Std.HashSet FactNode) (out : FactCert p) :
      ℕ → FactCert p
    | 0 => out
    | fuel + 1 =>
      match stack with
      | [] => out
      | (true, node) :: rest =>
        match node with
        | .bool w =>
          match idx.boolSteps[w]?.join with
          | some (.derived r y P, _) =>
            match mapRow? r with
            | some r' => go rest visited (out.push (.derived r' y P)) fuel
            | none => go rest visited out fuel
          | _ => go rest visited out fuel
        | .excl u v =>
          match idx.exclSteps[(u, v)]? with
          | some (.derivedExcl r y w P, _) =>
            match mapRow? r with
            | some r' => go rest visited (out.push (.derivedExcl r' y w P)) fuel
            | none => go rest visited out fuel
          | _ => go rest visited out fuel
      | (false, node) :: rest =>
        if visited.contains node then go rest visited out fuel
        else
          let visited := visited.insert node
          match node with
          | .bool w =>
            match idx.boolSteps[w]?.join with
            | some (.bitRow r b, _) =>
              match mapRow? r with
              | some r' => go rest visited (out.push (.bitRow r' b)) fuel
              | none => go rest visited out fuel
            | some (.isZeroPair r1 r2 o, _) =>
              match mapRow? r1, mapRow? r2 with
              | some r1', some r2' => go rest visited (out.push (.isZeroPair r1' r2' o)) fuel
              | _, _ => go rest visited out fuel
            | some (.derived r _ _, deps) =>
              if (mapRow? r).isSome then
                go (deps.map (false, ·) ++ (true, node) :: rest) visited out fuel
              else go rest visited out fuel
            | _ => go rest visited out fuel
          | .excl u v =>
            match findOffsetRows idx mapRow? u v with
            | some (r1', r2') =>
              go rest visited (out.push (.offsetExcl r1' r2' u v)) fuel
            | none =>
              match idx.exclSteps[(u, v)]? with
              | some (.zeroProd r u' v', _) =>
                match mapRow? r with
                | some r' => go rest visited (out.push (.zeroProd r' u' v')) fuel
                | none => go rest visited out fuel
              | some (.derivedExcl r _ _ _, deps) =>
                if (mapRow? r).isSome then
                  go (deps.map (false, ·) ++ (true, node) :: rest) visited out fuel
                else go rest visited out fuel
              | _ => go rest visited out fuel

/-- Boolean wires appearing in both `A` and `B`. -/
private def sharedBoolWires (isBool : Array Bool) (A B : Coefficients p) : List ℕ :=
  A.filterMap fun (i, _) ↦ if i > 0 && isBool[i]?.getD false && B.any (·.1 == i) then some i else none

/-- Whether `A` and `B` contain a pair of mutually exclusive wires. -/
private def hasCrossExcl (idx : FactIndex p) (A B : Coefficients p) : Bool :=
  A.any fun (u, _) ↦ u > 0 && B.any fun (v, _) ↦ v > 0 && idx.queryExcl u v

/-- Try boolean and mutual-exclusion simplification on row `j` in `st`. -/
def simplifyBoolRowStep (idx : FactIndex p) (acc : InlineState p × Bool) (j : ℕ) :
    InlineState p × Bool :=
  let (st, changed) := acc
  let cur := st.1.1
  match cur.rows[j]? with
  | none => (st, changed)
  | some q =>
    if q.A.length * q.B.length > maxPoly4Terms then (st, changed)
    else
      let hasShared := !(sharedBoolWires idx.bools q.A q.B).isEmpty
      let hasExcl := hasCrossExcl idx q.A q.B
      if !hasShared && !hasExcl then (st, changed)
      else
        let f := Poly4.ofQuadratic q
        let roots := polyFactRoots idx.bools idx.queryExcl f
        if roots.isEmpty then (st, changed)
        else
          let miniCert := sliceFactCert idx (fun r ↦ if r == j then none else some r) roots
          if miniCert.isEmpty then (st, changed)
          else
            let excluded := (Array.replicate cur.rows.size false).setIfInBounds j true
            let (B, E) := evalFactCert cur.numWires cur.rows excluded miniCert
            let fRed := Poly4.reduceEnv (fun b ↦ B[b]?.getD false) (hasExclPair E) f
            match Poly4.toRow? cur.numWires fRed with
            | none => (st, changed)
            | some q' =>
              let becameLin := (Opt.linearForm? q.A q.B q.C).isNone &&
                (Opt.linearForm? q'.A q'.B q'.C).isSome
              if becameLin || Poly4.rowTerms q' < Poly4.rowTerms q then
                let (st, ok) := stepRowRewrite st j miniCert q'
                (st, changed || ok)
              else (st, changed)

/-- Simplify rows in place when boolean or mutual-exclusion reduction shrinks or linearizes them. -/
def simplifyBoolRows (st : InlineState p) (idx : FactIndex p) :
    InlineState p × Bool :=
  if !idx.hasAnyFact then (st, false)
  else
    foldRange 0 st.1.1.rows.size (st, false) (simplifyBoolRowStep idx)

/-- Candidate wire to inline in one round. -/
structure InlineCand (p : ℕ) where
  prio : ℕ
  uses : ℕ
  terms : ℕ
  wire : ℕ
  defRow : ℕ
  rhs : Poly4 p
  isLin : Bool

/-- Whether `P` shares a boolean wire or has a mutually exclusive wire with `q`. -/
private def sharesFactWire (idx : FactIndex p) (P : Poly4 p) (q : NormalQuadratic p) : Bool :=
  (Poly4.vars P).any fun u ↦
    (idx.bools[u]?.getD false && rowMentions u q) ||
    q.A.any (fun (v, _) ↦ v > 0 && idx.queryExcl u v) ||
    q.B.any (fun (v, _) ↦ v > 0 && idx.queryExcl u v) ||
    q.C.any (fun (v, _) ↦ v > 0 && idx.queryExcl u v)

/-- Compute candidate replacement rows and certificate when a wire inline passes cost checks. -/
def planWireInline? (cur : Rows p) (idx : FactIndex p)
    (origToCur : Array (Option ℕ)) (rowTouched : Array Bool) (rows0 : Array ℕ)
    (cand : InlineCand p) (dCur : ℕ) : Option (FactCert p × Array (ℕ × NormalQuadratic p)) :=
  let useJs := foldIdx rows0 #[] fun out r0 _ ↦
    if r0 == cand.defRow then out
    else match origToCur[r0]?.join with
      | some jCur => out.push jCur
      | none => out
  let (okSub, subFs) :=
    foldIdx useJs (true, (#[] : Array (ℕ × NormalQuadratic p × Poly4 p)))
      fun (ok, acc) jCur _ ↦
        if !ok then (false, acc)
        else
          match cur.rows[jCur]? with
          | none => (false, acc)
          | some qj =>
            if qj.A.length * qj.B.length > maxPoly4Terms then (false, acc)
            else
              match Poly4.substVar? cand.wire cand.rhs (Poly4.ofQuadratic qj) with
              | none => (false, acc)
              | some subF => (true, acc.push (jCur, qj, subF))
  if !okSub then none
  else
    let roots :=
      if !idx.hasAnyFact then []
      else
        (foldIdx subFs ([] : List FactNode) fun acc (_, _, subF) _ ↦
          polyFactRoots idx.bools idx.queryExcl subF ++ acc).eraseDups
    let miniCert :=
      if roots.isEmpty then #[]
      else
        sliceFactCert idx (fun r0 ↦
          if rowTouched[r0]?.getD true then none
          else match origToCur[r0]?.join with
            | some rCur =>
              if rCur == dCur || foldIdx useJs false (fun hit u _ ↦ hit || u == rCur) then none
              else some rCur
            | none => none) roots
    let (B, E) :=
      if miniCert.isEmpty then (#[], ({} : ExclPairs))
      else
        let excluded := foldIdx useJs
          ((Array.replicate cur.rows.size false).setIfInBounds dCur true)
          fun ex jCur _ ↦ ex.setIfInBounds jCur true
        evalFactCert cur.numWires cur.rows excluded miniCert
    let isBool (b : ℕ) : Bool := B[b]?.getD false
    let isExcl (u v : ℕ) : Bool := hasExclPair E u v
    let dTerms := match cur.rows[dCur]? with | some qd => Poly4.rowTerms qd | none => 0
    let (okAll, repls, oldTerms, newTerms, droppedQuad) :=
      foldIdx subFs (true, #[], dTerms, 0, false)
        fun (ok, repls, oldT, newT, dQuad) (jCur, qj, subF) _ ↦
          if !ok then (false, repls, oldT, newT, dQuad)
          else
            let redF := Poly4.reduceEnv isBool isExcl subF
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
      (useJs.size == 1 && newTerms ≤ maxPoly4Terms) ||
      (droppedQuad && newTerms ≤ oldTerms + (if cand.isLin then maxPoly4Terms else inlineCap)))
    if accept then some (miniCert, repls) else none

/-- Try committing one candidate wire inline and update row-tracking arrays on commit. -/
def inlineCandStep (idx : FactIndex p)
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
      match planWireInline? st.1.1 idx origToCur rowTouched rows0 cand dCur with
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
def inlineWiresRound (st : InlineState p) (idx : FactIndex p)
    (useRows : Array (Array ℕ)) (mulUses : Array ℕ) : InlineState p × Bool :=
  let startRows := st.1.1
  let m := startRows.rows.size
  let cands := foldIdx startRows.rows ([] : List (InlineCand p)) fun acc q d ↦
    (defsFromRow startRows.numInputs useRows q).foldl (init := acc) fun acc (y, P, isLin) ↦
      let u := (useRows[y]?.getD #[]).size
      let mu := mulUses[y]?.getD 0
      if isLin then
        if u ≤ 128 then ⟨0, u, P.length, y, d, P, true⟩ :: acc else acc
      else if u == 2 then
        let prio := if mu == 0 then 1 else 2
        ⟨prio, u, P.length, y, d, P, false⟩ :: acc
      else if u ≤ 6 then
        let ok := mu == 0 || foldIdx (useRows[y]?.getD #[]) false fun found j _ ↦
          found || (j != d && match startRows.rows[j]? with
            | some qj => sharesFactWire idx P qj
            | none => false)
        if ok then
          let prio := if mu == 0 then 3 else 4
          ⟨prio, u, P.length, y, d, P, false⟩ :: acc
        else acc
      else acc
  let sorted := cands.mergeSort fun a b ↦
    a.prio < b.prio ||
    (a.prio == b.prio && (a.uses < b.uses || (a.uses == b.uses && a.terms ≤ b.terms)))
  let origToCur : Array (Option ℕ) := Array.ofFn fun i : Fin m ↦ some i.val
  let rowTouched : Array Bool := Array.replicate m false
  let (st, _, _, changed) :=
    sorted.foldl (inlineCandStep idx useRows) (st, origToCur, rowTouched, false)
  (st, changed)

/-- Run one full round of fact discovery, row simplification and wire inlining. -/
def runRound (st : InlineState p) : InlineState p × Bool :=
  let (useRows, mulUses) := buildWireStats st.1.1
  let idx := discoverFacts st.1.1 useRows
  let (st, c1) := simplifyBoolRows st idx
  let (useRows, mulUses) := if c1 then buildWireStats st.1.1 else (useRows, mulUses)
  let idx := if c1 then discoverFacts st.1.1 useRows else idx
  let (st, c2) := inlineWiresRound st idx useRows mulUses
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
