import Clap.Compiler.Opt.Poly4

/-!
# Post-lowering interval analysis and binary decomposition certificates

Certifies non-wrapping integer bounds and unified binary decompositions over lowered rows.
-/

namespace Clap.Opt.Inline

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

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

/-- Verify that rows `q1` and `q2` form a valid `isZero` pair on flag wire `o`. -/
def checkIsZeroPair (q1 q2 : NormalQuadratic p) (o : ℕ) : Bool :=
  match extractIsZeroWitness q1 q2 o with
  | some (A, E, k1, k2) =>
    k1.val != 0 && k2.val != 0 &&
    (Poly4.sub (Poly4.ofQuadratic q1)
      (Poly4.add (Poly4.mulRaw A E)
        (Poly4.scale k1 (Poly4.sub (Poly4.const 1) (Poly4.var o))))).isEmpty &&
    (Poly4.sub (Poly4.ofQuadratic q2)
      (Poly4.scale k2 (Poly4.mulRaw (Poly4.var o) E))).isEmpty
  | none => false

/-- Compare two linear forms by their integer keys. -/
def coeffsEq (a b : Coefficients p) : Bool :=
  Opt.key a == Opt.key b

/-- Check whether `target` is a scalar multiple of `base`. -/
def coeffsProportional (target base : Coefficients p) : Bool :=
  match target with
  | [] => true
  | (w0, d0) :: _ =>
    match base with
    | (w1, b1) :: _ =>
      if w0 == w1 && b1.val != 0 then
        let _ : Mul (ZMod p) := inferInstance
        coeffsEq target (Opt.scaled (d0 * Opt.inv b1) base)
      else false
    | [] => false

/-- Extract nonzero scalar `k` such that `target` equals `k * base`. -/
def nonzeroScaleOf? (target base : Coefficients p) : Option (ZMod p) :=
  match target, base with
  | (w0, d0) :: _, (w1, b1) :: _ =>
    if w0 == w1 && d0.val != 0 && b1.val != 0 then
      let _ : Mul (ZMod p) := inferInstance
      let k := d0 * Opt.inv b1
      if k.val != 0 && coeffsEq target (Opt.scaled k base) then some k else none
    else none
  | _, _ => none

/-- Check whether `q` has zero `C` and factors proportional to `D` and `1 - D`. -/
def isFactoredBitFormRow (q : NormalQuadratic p) (D : Coefficients p) : Bool :=
  let _ : Mul (ZMod p) := inferInstance
  let cC := Opt.canonical q.C
  if !Opt.isZeroForm cC then false
  else
    let cA := Opt.canonical q.A
    let cB := Opt.canonical q.B
    let Dc := Opt.canonical D
    let compD := Opt.canonical ((0, 1) :: Opt.negated Dc)
    let dir1 :=
      match nonzeroScaleOf? cA Dc, nonzeroScaleOf? cB compD with
      | some k1, some k2 => (k1 * k2).val != 0
      | _, _ => false
    dir1 ||
      match nonzeroScaleOf? cA compD, nonzeroScaleOf? cB Dc with
      | some k1, some k2 => (k1 * k2).val != 0
      | _, _ => false

/-- Check whether row `q` is a nonzero multiple of `D - D^2`. -/
def isBitFormRow (q : NormalQuadratic p) (D : Coefficients p) : Bool :=
  if isFactoredBitFormRow q D then true
  else if q.A.length * q.B.length > maxPoly4Terms || D.length * D.length > maxPoly4Terms then false
  else
    let fD := Poly4.ofCoeffs D
    let g := Poly4.sub fD (Poly4.mulRaw fD fD)
    match g with
    | [] => false
    | (m0, g0) :: _ =>
      if g0.val == 0 then false
      else
        let _ : Mul (ZMod p) := inferInstance
        let fq := Poly4.ofQuadratic q
        let k := Poly4.coeffOf m0 fq * Opt.inv g0
        k.val != 0 && (Poly4.sub fq (Poly4.scale k g)).isEmpty

/-- Map from canonical linear form keys to verified integer bounds `(lo, hi)`. -/
abbrev BoundsMap := Std.HashMap (List (ℕ × ℕ)) (ℕ × ℕ)

/-- Seed bounds for the zero form and the constant one form. -/
def seedBounds (p : ℕ) : BoundsMap :=
  let m0 : BoundsMap := (Std.HashMap.emptyWithCapacity 32).insert [] (0, 0)
  if 1 < p then m0.insert [(0, 1)] (1, 1) else m0

/-- Insert a verified bound for `L`, intersecting with any existing bound. -/
def insertBound (bounds : BoundsMap) (L : Coefficients p) (lo hi : ℕ) : BoundsMap :=
  if !(lo ≤ hi && hi < p) then bounds
  else
    let k := Opt.key (Opt.canonical L)
    let (lo', hi') :=
      match bounds[k]? with
      | some (lo0, hi0) => (max lo0 lo, min hi0 hi)
      | none => (lo, hi)
    if lo' ≤ hi' && hi' < p then bounds.insert k (lo', hi') else bounds

/-- One justified interval derivation step over a row array. -/
inductive IntervalStep (p : ℕ) where
  | boolForm (row : ℕ) (D : Coefficients p)
  | isZeroFlag (row1 row2 : ℕ) (o : ℕ)
  | linearComb (row? : Option ℕ) (target : Coefficients p)
      (terms : List (ZMod p × Coefficients p))
  | mulBound (row : ℕ) (target : Coefficients p) (k : ZMod p) (negA negB : Bool)
  | zeroSumSqueeze (row : ℕ) (terms : List (ZMod p × Coefficients p))
  deriving Repr

/-- Sequence of interval justification steps. -/
abbrev IntervalCert (p : ℕ) := Array (IntervalStep p)

/-- Accumulate linear combination form and signed integer bounds for `terms`. -/
def evalCombTerms (bounds : BoundsMap) :
    List (ZMod p × Coefficients p) → Option (Coefficients p × ℕ × ℕ × ℕ × ℕ)
  | [] => some ([], 0, 0, 0, 0)
  | (c, L) :: rest =>
    if c.val == 0 then none
    else
      let Lc := Opt.canonical L
      match bounds[Opt.key Lc]? with
      | none => none
      | some (lo, hi) =>
        match evalCombTerms bounds rest with
        | none => none
        | some (rhsRest, posLo, posHi, negLo, negHi) =>
          let rhs := Opt.scaled c Lc ++ rhsRest
          if 2 * c.val ≤ p then
            let a := c.val
            some (rhs, a * lo + posLo, a * hi + posHi, negLo, negHi)
          else
            let b := p - c.val
            some (rhs, posLo, posHi, b * lo + negLo, b * hi + negHi)

/-- Accumulate nonnegative linear combination form and integer upper bound for `terms`. -/
def evalSqueezeTerms (bounds : BoundsMap) :
    List (ZMod p × Coefficients p) → Option (Coefficients p × ℕ)
  | [] => some ([], 0)
  | (c, L) :: rest =>
    if c.val == 0 then none
    else
      let Lc := Opt.canonical L
      match bounds[Opt.key Lc]? with
      | none => none
      | some (_, hi) =>
        match evalSqueezeTerms bounds rest with
        | none => none
        | some (rhsRest, hiRest) =>
          some (Opt.scaled c Lc ++ rhsRest, c.val * hi + hiRest)

/-- Record `(0, 0)` bounds for every term in a squeezed zero sum. -/
def insertZeroTerms (bounds : BoundsMap) :
    List (ZMod p × Coefficients p) → BoundsMap
  | [] => bounds
  | (_, L) :: rest => insertZeroTerms (insertBound bounds L 0 0) rest

/-- Validate one `IntervalStep` and update `bounds`, leaving `bounds` unchanged if invalid. -/
def applyIntervalStep (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (bounds : BoundsMap) (step : IntervalStep p) : BoundsMap :=
  match step with
  | .boolForm r D =>
    if !(Opt.isCanonical D && !D.isEmpty) then bounds
    else
      match rowAllowed rows excluded r with
      | none => bounds
      | some q =>
        if isBitFormRow q D then insertBound bounds D 0 1 else bounds
  | .isZeroFlag r1 r2 o =>
    if o == 0 then bounds
    else
      match rowAllowed rows excluded r1, rowAllowed rows excluded r2 with
      | some q1, some q2 =>
        if checkIsZeroPair q1 q2 o then insertBound bounds ([(o, (1 : ZMod p))] : Coefficients p) 0 1 else bounds
      | _, _ => bounds
  | .linearComb row? target terms =>
    match evalCombTerms bounds terms with
    | none => bounds
    | some (rhsRaw, posLo, posHi, negLo, negHi) =>
      if !(negHi ≤ posLo && posHi < p) then bounds
      else
        let targetC := Opt.canonical target
        let rhs := Opt.canonical rhsRaw
        let okEq :=
          match row? with
          | none => coeffsEq targetC rhs
          | some r =>
            match rowAllowed rows excluded r with
            | none => false
            | some qr =>
              match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
              | none => false
              | some Lr =>
                let diff := Opt.canonical (targetC ++ Opt.negated rhs)
                coeffsProportional diff (Opt.canonical Lr)
        if okEq then insertBound bounds targetC (posLo - negHi) (posHi - negLo) else bounds
  | .mulBound r target k negA negB =>
    if !(k.val != 0 && 2 * k.val ≤ p) then bounds
    else
      match rowAllowed rows excluded r with
      | none => bounds
      | some q =>
        let cA := if negA then Opt.negated (Opt.canonical q.A) else Opt.canonical q.A
        let cB := if negB then Opt.negated (Opt.canonical q.B) else Opt.canonical q.B
        let cC := if negA != negB then Opt.negated (Opt.canonical q.C) else Opt.canonical q.C
        match bounds[Opt.key cA]?, bounds[Opt.key cB]? with
        | some (lo1, hi1), some (lo2, hi2) =>
          let targetC := Opt.canonical target
          if coeffsEq targetC (Opt.scaled k cC) && k.val * (hi1 * hi2) < p then
            insertBound bounds targetC (k.val * (lo1 * lo2)) (k.val * (hi1 * hi2))
          else bounds
        | _, _ => bounds
  | .zeroSumSqueeze r terms =>
    match rowAllowed rows excluded r with
    | none => bounds
    | some qr =>
      match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
      | none => bounds
      | some Lr =>
        let Lrc := Opt.canonical Lr
        match evalSqueezeTerms bounds terms with
        | none => bounds
        | some (rhsRaw, totalHi) =>
          if totalHi < p && coeffsProportional (Opt.canonical rhsRaw) Lrc then
            insertZeroTerms bounds terms
          else bounds

/-- Evaluate an interval certificate over non-excluded rows. -/
def evalIntervalCert (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (cert : IntervalCert p) : BoundsMap :=
  foldIdx cert (seedBounds p) fun bounds step _ ↦
    applyIntervalStep rows excluded bounds step

/-- Unified representation of a raw or top-bit-eliminated binary decomposition. -/
structure BinDecomp (p : ℕ) where
  width : ℕ
  expr : Coefficients p
  digits : Array (Coefficients p)
  recompRow : Option ℕ
  deriving Repr

/-- Weighted sum of binary digits starting at power `t`. -/
def sumDigitsAux (t : ℕ) : List (Coefficients p) → Coefficients p
  | [] => []
  | D :: rest => Opt.scaled ((2 : ZMod p) ^ t) (Opt.canonical D) ++ sumDigitsAux (t + 1) rest

/-- Canonical recomposed linear form of a binary decomposition. -/
def decompSum (decomp : BinDecomp p) : Coefficients p :=
  Opt.canonical (sumDigitsAux 0 decomp.digits.toList)

/-- Check that every digit form has a verified upper bound of at most one. -/
def allDigitsBit (bounds : BoundsMap) : List (Coefficients p) → Bool
  | [] => true
  | D :: rest =>
    match bounds[Opt.key (Opt.canonical D)]? with
    | some (_, hi) => hi ≤ 1 && allDigitsBit bounds rest
    | none => false

/-- Verify a binary decomposition against verified bounds and non-excluded rows. -/
def checkBinDecomp (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (bounds : BoundsMap) (decomp : BinDecomp p) : Bool :=
  if !(2 ^ decomp.width ≤ p && decomp.digits.size == decomp.width) then false
  else if !allDigitsBit bounds decomp.digits.toList then false
  else
    let sumD := decompSum decomp
    let exprC := Opt.canonical decomp.expr
    match decomp.recompRow with
    | none => coeffsEq exprC sumD
    | some r =>
      match rowAllowed rows excluded r with
      | none => false
      | some qr =>
        match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
        | none => false
        | some Lr =>
          coeffsProportional (Opt.canonical (sumD ++ Opt.negated exprC)) (Opt.canonical Lr)

/-! ### Heuristic interval discovery and certificate slicing -/

/-- Discovered binary decomposition together with its constituent rows and bit slots. -/
structure DiscoveredDecomp (p : ℕ) where
  decomp : BinDecomp p
  elimIdx? : Option ℕ
  digitRows : Array ℕ
  bitSlots? : Option (Array (ℕ × ℕ))
  droppedRows : Array ℕ

/-- Indexed interval bounds with a dependency DAG for minimal certificate slicing. -/
structure IntervalIndex (p : ℕ) where
  bounds : BoundsMap
  steps : Array (IntervalStep p × List ℕ)
  keyStep : Std.HashMap (List (ℕ × ℕ)) ℕ
  decomps : Array (DiscoveredDecomp p)
  bitFormRows : Array (ℕ × Coefficients p)

/-- Extract candidate bit-form linear expressions `D` from a quadratic row. -/
def extractBitFormCands (q : NormalQuadratic p) : List (Coefficients p) :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  let cA := Opt.canonical q.A
  let cB := Opt.canonical q.B
  let cC := Opt.canonical q.C
  if Opt.isZeroForm cC then
    let (_, ah) := Opt.splitConst cA
    let (_, bh) := Opt.splitConst cB
    let homCands :=
      match ah, bh with
      | (w1, a1) :: _, (w2, b1) :: _ =>
        if w1 == w2 && a1.val != 0 && b1.val != 0 then
          let r := -(b1 * Opt.inv a1)
          match Opt.canonical (Opt.scaled r cA ++ cB) with
          | [(0, k2)] =>
            if k2.val != 0 then
              let invK2 := Opt.inv k2
              let d1 := Opt.canonical (Opt.scaled (r * invK2) cA)
              let d2 := Opt.canonical (Opt.scaled invK2 cB)
              [d1, d2]
            else []
          | _ => []
        else []
      | _, _ => []
    let cands1 :=
      match Opt.splitConst cB with
      | (b0, bh) =>
        if b0.val != 0 && !bh.isEmpty then
          let invB0 := Opt.inv b0
          let bhNorm := Opt.scaled invB0 bh
          let d1 := Opt.negated bhNorm
          let d2 := Opt.canonical ((0, 1) :: bhNorm)
          [d1, d2]
        else []
    let cands2 :=
      match Opt.splitConst cA with
      | (a0, ah) =>
        if a0.val != 0 && !ah.isEmpty then
          let invA0 := Opt.inv a0
          let ahNorm := Opt.scaled invA0 ah
          let d1 := Opt.negated ahNorm
          let d2 := Opt.canonical ((0, 1) :: ahNorm)
          [d1, d2]
        else []
    let raw := homCands ++ cands1 ++ cands2
    raw.filter fun D ↦ !D.isEmpty && isBitFormRow q D
  else if q.A.length * q.B.length > maxPoly4Terms then []
  else
      let singleCand :=
        match cA, cB with
        | [(w1, _)], [(w2, _)] =>
          if w1 > 0 && w1 == w2 && isBitFormRow q [(w1, 1)] then [[(w1, 1)]] else []
        | _, _ => []
      if !singleCand.isEmpty then singleCand
      else
        let (_, ah) := Opt.splitConst cA
        let (_, bh) := Opt.splitConst cB
        let (_, ch) := Opt.splitConst cC
        match ah, bh, ch with
        | (_, a1) :: _, (_, b1) :: _, (_, c1) :: _ =>
          if a1.val != 0 && b1.val != 0 && c1.val != 0 then
            let _ : Mul (ZMod p) := inferInstance
            let scale := a1 * b1 * Opt.inv c1
            let d1 := Opt.canonical (Opt.scaled scale cC)
            if !d1.isEmpty && isBitFormRow q d1 then [d1] else []
          else []
        | _, _, _ => []

/-- Collect step indices for a list of canonical linear form keys. -/
private def stepDepsOfKeys (keyStep : Std.HashMap (List (ℕ × ℕ)) ℕ)
    (keys : List (List (ℕ × ℕ))) : List ℕ :=
  keys.filterMap fun k ↦ keyStep[k]?

/-- Record a step into the interval index when it tightens any target key bound. -/
private def recordIntervalStep (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (idx : IntervalIndex p) (step : IntervalStep p) (targets : List (Coefficients p))
    (inputKeys : List (List (ℕ × ℕ))) : IntervalIndex p × Bool :=
  let nextBounds := applyIntervalStep rows excluded idx.bounds step
  let improved := targets.filterMap fun t ↦
    let k := Opt.key (Opt.canonical t)
    match nextBounds[k]? with
    | none => none
    | some (lo', hi') =>
      match idx.bounds[k]? with
      | some (lo0, hi0) => if lo' > lo0 || hi' < hi0 then some k else none
      | none => some k
  if improved.isEmpty then (idx, false)
  else
    let priorDeps := stepDepsOfKeys idx.keyStep improved
    let inDeps := stepDepsOfKeys idx.keyStep inputKeys
    let deps := (priorDeps ++ inDeps).eraseDups
    let sid := idx.steps.size
    let steps := idx.steps.push (step, deps)
    let keyStep := improved.foldl (fun ks k ↦ ks.insert k sid) idx.keyStep
    ({ idx with bounds := nextBounds, steps := steps, keyStep := keyStep }, true)

/-- Slice a topologically ordered subcertificate from `steps` for `roots`. -/
def sliceIntervalCert (steps : Array (IntervalStep p × List ℕ)) (roots : List ℕ) :
    IntervalCert p :=
  let fuel := 4 * (steps.size + roots.length) + 16
  go (roots.eraseDups.map (false, ·)) ({} : Std.HashSet ℕ) #[] fuel
where
  go (stack : List (Bool × ℕ)) (visited : Std.HashSet ℕ) (out : IntervalCert p) :
      ℕ → IntervalCert p
    | 0 => out
    | fuel + 1 =>
      match stack with
      | [] => out
      | (done, sid) :: rest =>
        if done then
          if visited.contains sid then go rest visited out fuel
          else
            match steps[sid]? with
            | some (step, _) => go rest (visited.insert sid) (out.push step) fuel
            | none => go rest (visited.insert sid) out fuel
        else if visited.contains sid then
          go rest visited out fuel
        else
          match steps[sid]? with
          | none => go rest visited out fuel
          | some (_, deps) =>
            let unseen := deps.filter (!visited.contains ·)
            let nextStack := unseen.map (false, ·) ++ (true, sid) :: rest
            go nextStack visited out fuel

/-- Precompute a map from `2 ^ k` values below `p` to their exponent `k`. -/
private def buildPow2Table (p : ℕ) : Std.HashMap ℕ ℕ :=
  go 0 1 (Std.HashMap.emptyWithCapacity 64) (Nat.log2 p + 2)
where
  go (k pow : ℕ) (tbl : Std.HashMap ℕ ℕ) : ℕ → Std.HashMap ℕ ℕ
    | 0 => tbl
    | fuel + 1 =>
      if pow < p then
        go (k + 1) (pow * 2) (tbl.insert pow k) fuel
      else tbl

/-- Build single-wire bit-row map and occurrence counts over non-excluded rows. -/
private def buildAllowedUseRows (rows : Rows p) (excluded : Array Bool) : Array (Array ℕ) :=
  let n := rows.numWires
  let mark0 : Array ℕ := Array.replicate n 0
  let use0 : Array (Array ℕ) := Array.replicate n #[]
  let (useRows, _) :=
    foldIdx rows.rows (use0, mark0) fun (useRows, mark) q r ↦
      if excluded[r]?.getD false then (useRows, mark)
      else
        let (ws, mark) := Opt.wiresOf mark (r + 1) q
        let useRows := ws.foldl (init := useRows) fun ur w ↦
          if w == 0 || w ≥ n then ur else ur.modify w (·.push r)
        (useRows, mark)
  useRows

/-- Record an on-demand `.linearComb none L` step into `idx` when all wires of `L` are bounded. -/
private def ensureLinearBound (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (idx : IntervalIndex p) (L : Coefficients p) : IntervalIndex p :=
  let Lc := Opt.canonical L
  if Lc.isEmpty || idx.bounds.contains (Opt.key Lc) then idx
  else
    let termsOpt : Option (List (ZMod p × Coefficients p)) :=
      Lc.foldl (init := some []) fun acc? (w, c) ↦
        match acc? with
        | none => none
        | some acc =>
          let base : Coefficients p := if w == 0 then [(0, 1)] else [(w, 1)]
          if c.val != 0 && idx.bounds.contains (Opt.key base) then
            some ((c, base) :: acc)
          else none
    match termsOpt with
    | none => idx
    | some revTerms =>
      let terms := revTerms.reverse
      let step := IntervalStep.linearComb none Lc terms
      let inKeys := terms.map fun (_, b) ↦ Opt.key b
      (recordIntervalStep rows excluded idx step [Lc] inKeys).1

/-- Evaluate a certified interval bound on any linear form `L` with a sliced certificate. -/
def IntervalIndex.evalLinearBound (idx : IntervalIndex p) (L : Coefficients p) :
    Option ((ℕ × ℕ) × IntervalCert p) :=
  let Lc := Opt.canonical L
  let kL := Opt.key Lc
  if Lc.isEmpty then some ((0, 0), #[])
  else
    let direct? := idx.bounds[kL]?
    let termsOpt : Option (List (ZMod p × Coefficients p)) :=
      Lc.foldl (init := some []) fun acc? (w, c) ↦
        match acc? with
        | none => none
        | some acc =>
          let base : Coefficients p := if w == 0 then [(0, 1)] else [(w, 1)]
          if c.val != 0 && idx.bounds.contains (Opt.key base) then
            some ((c, base) :: acc)
          else none
    let comb? : Option ((ℕ × ℕ) × IntervalStep p × List ℕ) :=
      match termsOpt with
      | none => none
      | some revTerms =>
        let terms := revTerms.reverse
        match evalCombTerms idx.bounds terms with
        | none => none
        | some (_, posLo, posHi, negLo, negHi) =>
          if negHi ≤ posLo && posHi < p then
            let step := IntervalStep.linearComb none Lc terms
            let roots := stepDepsOfKeys idx.keyStep (terms.map fun (_, b) ↦ Opt.key b)
            some ((posLo - negHi, posHi - negLo), step, roots)
          else none
    match direct?, comb? with
    | some (lo0, hi0), some ((lo1, hi1), step, combRoots) =>
      let lo := max lo0 lo1
      let hi := min hi0 hi1
      if lo ≤ hi && hi < p then
        let dirRoots := match idx.keyStep[kL]? with | some s => [s] | none => []
        if lo > lo0 || hi < hi0 then
          let baseCert := sliceIntervalCert idx.steps (dirRoots ++ combRoots)
          some ((lo, hi), baseCert.push step)
        else
          some ((lo0, hi0), sliceIntervalCert idx.steps dirRoots)
      else none
    | some (lo0, hi0), none =>
      let dirRoots := match idx.keyStep[kL]? with | some s => [s] | none => []
      some ((lo0, hi0), sliceIntervalCert idx.steps dirRoots)
    | none, some ((lo1, hi1), step, combRoots) =>
      let baseCert := sliceIntervalCert idx.steps combRoots
      some ((lo1, hi1), baseCert.push step)
    | none, none => none

/-- Recover a Form 2 binary decomposition from a multi-term bit-form row `D * (1 - D) = 0`. -/
private def tryForm2Decomp (pow2Tbl : Std.HashMap ℕ ℕ) (useRows : Array (Array ℕ))
    (singleBitRow : Std.HashMap ℕ ℕ) (idx : IntervalIndex p) (rowIdx : ℕ) (D : Coefficients p) :
    Option (DiscoveredDecomp p) :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  let boolTerms := D.filter fun (w, c) ↦ w > 0 && c.val != 0 && singleBitRow.contains w
  if boolTerms.isEmpty then none
  else
    let twoUse := boolTerms.filter fun (w, _) ↦ (useRows[w]?.getD #[]).size == 2
    let seedTerms := (twoUse.take 2 ++ boolTerms.take 2).eraseDups
    let candKs : List ℕ :=
      (seedTerms.flatMap fun (_, c) ↦
        let invNeg := -(Opt.inv c)
        [0, 1, 2].filterMap fun t0 ↦
          let val := (invNeg * ((2 : ZMod p) ^ t0)).val
          pow2Tbl[val]?).eraseDups
    candKs.foldl (init := none) fun best k ↦
      if !(2 ^ (k + 1) ≤ p) then best
      else
        let S := Opt.canonical (Opt.scaled ((2 : ZMod p) ^ k) D)
        let rec scan (t pow2 : ℕ) (digits : Array (Coefficients p)) (dRows : Array ℕ)
            (slots : Array (ℕ × ℕ)) (allSingle : Bool) (used : Std.HashSet ℕ)
            (eExtra : Coefficients p) : ℕ →
            ℕ × Array (Coefficients p) × Array ℕ × Array (ℕ × ℕ) × Bool × Coefficients p
          | 0 => (t, digits, dRows, slots, allSingle, eExtra)
          | fuel + 1 =>
            if !(pow2 * 2 ≤ p) then (t, digits, dRows, slots, allSingle, eExtra)
            else if t == k then
              scan (t + 1) (pow2 * 2) (digits.push D) (dRows.push rowIdx) slots allSingle used
                eExtra fuel
            else
              let targetNeg : ZMod p := -((pow2 : ℕ) : ZMod p)
              let targetPos : ZMod p := ((pow2 : ℕ) : ZMod p)
              let negCands := S.filter fun (w, c) ↦
                w > 0 && !used.contains w && singleBitRow.contains w && c.val == targetNeg.val
              let pickNeg :=
                match negCands.find? fun (w, _) ↦ (useRows[w]?.getD #[]).size == 2 with
                | some x => some x
                | none => negCands.head?
              match pickNeg with
              | some (w, _) =>
                let br := singleBitRow[w]?.getD rowIdx
                scan (t + 1) (pow2 * 2) (digits.push [(w, 1)]) (dRows.push br)
                  (slots.push (w, t)) allSingle (used.insert w) ((w, targetPos) :: eExtra) fuel
              | none =>
                let posCands := S.filter fun (w, c) ↦
                  w > 0 && !used.contains w && singleBitRow.contains w && c.val == targetPos.val
                match posCands.head? with
                | some (w, _) =>
                  let comp : Coefficients p := Opt.canonical [(0, 1), (w, -1)]
                  if idx.bounds.contains (Opt.key comp) then
                    let br := singleBitRow[w]?.getD rowIdx
                    let compTerm := Opt.scaled targetPos comp
                    scan (t + 1) (pow2 * 2) (digits.push comp) (dRows.push br) slots false
                      (used.insert w) (compTerm ++ eExtra) fuel
                  else (t, digits, dRows, slots, allSingle, eExtra)
                | none => (t, digits, dRows, slots, allSingle, eExtra)
        let (wd, digits, dRows, slots, allSingle, eExtra) :=
          scan 0 1 #[] #[] #[] true {} [] (Nat.log2 p + 2)
        if wd < 2 || k ≥ wd || !(2 ^ wd ≤ p) then best
        else
          let expr := Opt.canonical (S ++ eExtra)
          let dec : BinDecomp p := ⟨wd, expr, digits, none⟩
          let dropped := dRows.toList.eraseDups.toArray
          let disc : DiscoveredDecomp p :=
            ⟨dec, some k, dRows, if allSingle then some slots else none, dropped⟩
          match best with
          | none => some disc
          | some prev =>
            if disc.decomp.width > prev.decomp.width ||
                (disc.decomp.width == prev.decomp.width &&
                  disc.decomp.expr.length < prev.decomp.expr.length) then some disc
            else best

/-- Recover a Form 1 binary decomposition from a linear recomposition row. -/
private def tryForm1Decomp (useRows : Array (Array ℕ)) (singleBitRow : Std.HashMap ℕ ℕ)
    (rowIdx : ℕ) (Lrc : Coefficients p) : Option (DiscoveredDecomp p) :=
  let _ : Mul (ZMod p) := inferInstance
  let boolTerms := Lrc.filter fun (w, c) ↦ w > 0 && c.val != 0 && singleBitRow.contains w
  if boolTerms.isEmpty then none
  else
    let twoUse := boolTerms.filter fun (w, _) ↦ (useRows[w]?.getD #[]).size == 2
    let seed? := twoUse.head? <|> boolTerms.head?
    match seed? with
    | none => none
    | some (_, c0) =>
      let S := Opt.canonical (Opt.scaled (Opt.inv c0) Lrc)
      let rec scan (t pow2 : ℕ) (digits : Array (Coefficients p)) (dRows : Array ℕ)
          (slots : Array (ℕ × ℕ)) (used : Std.HashSet ℕ) (subTerms : Coefficients p) : ℕ →
          ℕ × Array (Coefficients p) × Array ℕ × Array (ℕ × ℕ) × Coefficients p
        | 0 => (t, digits, dRows, slots, subTerms)
        | fuel + 1 =>
          if !(pow2 * 2 ≤ p) then (t, digits, dRows, slots, subTerms)
          else
            let targetPos : ZMod p := ((pow2 : ℕ) : ZMod p)
            let cands := S.filter fun (w, c) ↦
              w > 0 && !used.contains w && singleBitRow.contains w && c.val == targetPos.val
            let pick :=
              match cands.find? fun (w, _) ↦ (useRows[w]?.getD #[]).size == 2 with
              | some x => some x
              | none => cands.head?
            match pick with
            | none => (t, digits, dRows, slots, subTerms)
            | some (w, _) =>
              let br := singleBitRow[w]?.getD rowIdx
              scan (t + 1) (pow2 * 2) (digits.push [(w, 1)]) (dRows.push br)
                (slots.push (w, t)) (used.insert w) ((w, targetPos) :: subTerms) fuel
      let (wd, digits, dRows, slots, subTerms) := scan 0 1 #[] #[] #[] {} [] (Nat.log2 p + 2)
      if wd < 2 || !(2 ^ wd ≤ p) then none
      else
        let expr := Opt.canonical (Opt.negated (Opt.canonical (S ++ Opt.negated subTerms)))
        if expr.isEmpty then none
        else
          let dec : BinDecomp p := ⟨wd, expr, digits, some rowIdx⟩
          let dropped := (dRows.push rowIdx).toList.eraseDups.toArray
          some ⟨dec, none, dRows, some slots, dropped⟩

/-- Run one propagation sweep over decompositions, linear rows and quadratic rows. -/
private def propagateIntervalPass (rows : Array (NormalQuadratic p)) (excluded : Array Bool)
    (idx : IntervalIndex p) : IntervalIndex p × Bool :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  -- Propagate binary decomposition recomposition bounds.
  let (idx, changed) :=
    foldIdx idx.decomps (idx, false) fun (idx, ch) disc _ ↦
      let dec := disc.decomp
      if !(2 ^ dec.width ≤ p && allDigitsBit idx.bounds dec.digits.toList) then (idx, ch)
      else
        let (termsRev, inKeys) :=
          foldIdx dec.digits ([], []) fun (ts, ks) D t ↦
            let Dc := Opt.canonical D
            ((((2 : ZMod p) ^ t), Dc) :: ts, Opt.key Dc :: ks)
        let terms := termsRev.reverse
        let step := IntervalStep.linearComb dec.recompRow (Opt.canonical dec.expr) terms
        let (idx, ok) := recordIntervalStep rows excluded idx step [dec.expr] inKeys
        (idx, ch || ok)
  -- Propagate linear rows and non-negative zero-sum squeezes.
  let (idx, changed) :=
    foldIdx rows (idx, changed) fun (idx, ch) q r ↦
      if excluded[r]?.getD false then (idx, ch)
      else
        match Opt.linearForm? (Opt.canonical q.A) (Opt.canonical q.B) q.C with
        | none => (idx, ch)
        | some Lr =>
          let Lrc := Opt.canonical Lr
          if Lrc.isEmpty || Lrc.length > 32 then (idx, ch)
          else
            -- Single-wire linear solves.
            let (idx, ch) :=
              Lrc.foldl (init := (idx, ch)) fun (idx, ch) (v, cv) ↦
                if v == 0 || cv.val == 0 then (idx, ch)
                else
                  let invNeg := -(Opt.inv cv)
                  let termsOpt :=
                    Lrc.foldl (init := some []) fun acc? (u, cu) ↦
                      match acc? with
                      | none => none
                      | some acc =>
                        if u == v then some acc
                        else
                          let base : Coefficients p := if u == 0 then [(0, 1)] else [(u, 1)]
                          let cEff := invNeg * cu
                          if cEff.val == 0 then some acc
                          else if idx.bounds.contains (Opt.key base) then
                            some ((cEff, base) :: acc)
                          else none
                  match termsOpt with
                  | none => (idx, ch)
                  | some revTerms =>
                    let terms := revTerms.reverse
                    let step := IntervalStep.linearComb (some r) [(v, 1)] terms
                    let inKeys := terms.map fun (_, b) ↦ Opt.key b
                    let (idx, ok) := recordIntervalStep rows excluded idx step [[(v, 1)]] inKeys
                    (idx, ch || ok)
            -- Non-negative zero-sum squeeze on `Lrc` or `-Lrc`.
            let trySqueeze (idx : IntervalIndex p) (ch : Bool) (cand : Coefficients p) :
                IntervalIndex p × Bool :=
              if cand.any fun (w, c) ↦ w == 0 || !(2 * c.val ≤ p) then (idx, ch)
              else
                let termsOpt :=
                  cand.foldl (init := some ([], 0)) fun acc? (w, c) ↦
                    match acc? with
                    | none => none
                    | some (ts, tot) =>
                      match idx.bounds[Opt.key ([(w, (1 : ZMod p))] : Coefficients p)]? with
                      | none => none
                      | some (_, hi) =>
                        let tot' := tot + c.val * hi
                        if tot' < p then some ((c, [(w, 1)]) :: ts, tot') else none
                match termsOpt with
                | none => (idx, ch)
                | some (revTerms, _) =>
                  let terms := revTerms.reverse
                  let step := IntervalStep.zeroSumSqueeze r terms
                  let targets := terms.map (·.2)
                  let inKeys := targets.map fun t ↦ Opt.key t
                  let (idx, ok) := recordIntervalStep rows excluded idx step targets inKeys
                  (idx, ch || ok)
            let (idx, ch) := trySqueeze idx ch Lrc
            trySqueeze idx ch (Opt.negated Lrc)
  -- Propagate quadratic product bounds.
  let (idx, changed) :=
    foldIdx rows (idx, changed) fun (idx, ch) q r ↦
      if excluded[r]?.getD false then (idx, ch)
      else if (Opt.linearForm? (Opt.canonical q.A) (Opt.canonical q.B) q.C).isSome then (idx, ch)
      else
        let cA := Opt.canonical q.A
        let cB := Opt.canonical q.B
        let cC := Opt.canonical q.C
        if cC.isEmpty || cA.length > 8 || cB.length > 8 then (idx, ch)
        else
          let idx := ensureLinearBound rows excluded idx cA
          let idx := ensureLinearBound rows excluded idx (Opt.negated cA)
          let idx := ensureLinearBound rows excluded idx cB
          let idx := ensureLinearBound rows excluded idx (Opt.negated cB)
          let signs : List (Bool × Bool) :=
            [(false, false), (true, false), (false, true), (true, true)]
          signs.foldl (init := (idx, ch)) fun (idx, ch) (negA, negB) ↦
            let aF := if negA then Opt.negated cA else cA
            let bF := if negB then Opt.negated cB else cB
            let cF := if negA != negB then Opt.negated cC else cC
            let kA := Opt.key aF
            let kB := Opt.key bF
            match idx.bounds[kA]?, idx.bounds[kB]? with
            | some (_, hi1), some (_, hi2) =>
              if !(hi1 * hi2 < p) then (idx, ch)
              else
                let (idx, ch) :=
                  let step := IntervalStep.mulBound r cF 1 negA negB
                  let (idx, ok) := recordIntervalStep rows excluded idx step [cF] [kA, kB]
                  (idx, ch || ok)
                match cF with
                | [(y, cy)] =>
                  if y > 0 && cy.val != 0 && cy.val != 1 then
                    let k := Opt.inv cy
                    if 2 * k.val ≤ p && k.val * (hi1 * hi2) < p then
                      let step := IntervalStep.mulBound r [(y, 1)] k negA negB
                      let (idx, ok) :=
                        recordIntervalStep rows excluded idx step [[(y, 1)]] [kA, kB]
                      (idx, ch || ok)
                    else (idx, ch)
                  else (idx, ch)
                | _ => (idx, ch)
            | _, _ => (idx, ch)
  (idx, changed)

/-- Discover global interval bounds and binary decompositions over non-excluded rows. -/
def discoverIntervals (rows : Rows p) (excluded : Array Bool) : IntervalIndex p :=
  let _ : Neg (ZMod p) := inferInstance
  let useRows := buildAllowedUseRows rows excluded
  let idx0 : IntervalIndex p := ⟨seedBounds p, #[], {}, #[], #[]⟩
  -- Seed bit-form rows and `isZero` flags.
  let (idx, singleBitRow, multiBitRows) :=
    foldIdx rows.rows (idx0, ({} : Std.HashMap ℕ ℕ), (#[] : Array (ℕ × Coefficients p)))
      fun (idx, sbr, mbr) q r ↦
        if excluded[r]?.getD false then (idx, sbr, mbr)
        else
          let (idx, sbr, mbr) :=
            let cands := extractBitFormCands q
            let pick? :=
              (cands.find? fun D ↦ match D with | [(w, c)] => w > 0 && c.val == 1 | _ => false)
                <|> cands.head?
            match pick? with
            | none => (idx, sbr, mbr)
            | some D =>
              let (idx, _) := recordIntervalStep rows.rows excluded idx (.boolForm r D) [D] []
              let comp := Opt.canonical ((0, 1) :: Opt.negated D)
              let (idx, _) :=
                if !comp.isEmpty then
                  let step := IntervalStep.linearComb none comp [(1, [(0, 1)]), (-1, D)]
                  recordIntervalStep rows.rows excluded idx step [comp] [Opt.key D]
                else (idx, false)
              let idx := { idx with bitFormRows := idx.bitFormRows.push (r, D) }
              match D with
              | [(w, c)] =>
                if w > 0 && c.val == 1 then
                  (idx, if sbr.contains w then sbr else sbr.insert w r, mbr)
                else (idx, sbr, mbr.push (r, D))
              | _ => (idx, sbr, mbr.push (r, D))
          -- Check `isZero` product rows `o * E = 0` paired with a row mentioning `o`.
          let idx :=
            if q.C.isEmpty then
              let flagCands : List ℕ :=
                (match q.A with | [(o, _)] => if o > 0 then [o] else [] | _ => []) ++
                (match q.B with | [(o, _)] => if o > 0 then [o] else [] | _ => [])
              flagCands.foldl (init := idx) fun idx o ↦
                if o ≥ rows.numWires || idx.bounds.contains (Opt.key ([(o, (1 : ZMod p))] : Coefficients p)) then idx
                else
                  let peers := useRows[o]?.getD #[]
                  let found := foldIdx peers none fun found r1 _ ↦
                    if found.isSome || r1 == r || excluded[r1]?.getD false then found
                    else
                      match rows.rows[r1]? with
                      | some q1 => if checkIsZeroPair q1 q o then some r1 else none
                      | none => none
                  match found with
                  | some r1 =>
                    let (idx, _) :=
                      recordIntervalStep rows.rows excluded idx (.isZeroFlag r1 r o) [[(o, 1)]] []
                    let comp : Coefficients p := Opt.canonical [(0, 1), (o, -1)]
                    let step := IntervalStep.linearComb none comp [(1, [(0, 1)]), (-1, [(o, 1)])]
                    (recordIntervalStep rows.rows excluded idx step [comp] [Opt.key ([(o, (1 : ZMod p))] : Coefficients p)]).1
                  | none => idx
            else idx
          (idx, sbr, mbr)
  -- Discover Form 2 binary decompositions from multi-term bit-form rows.
  let pow2Tbl := buildPow2Table p
  let decomps : Array (DiscoveredDecomp p) :=
    foldIdx multiBitRows #[] fun acc (r, D) _ ↦
      let comp := Opt.canonical ((0, 1) :: Opt.negated D)
      let c1 := tryForm2Decomp pow2Tbl useRows singleBitRow idx r D
      let c2 :=
        if !comp.isEmpty && isBitFormRow (rows.rows[r]?.getD ⟨[], [], []⟩) comp then
          tryForm2Decomp pow2Tbl useRows singleBitRow idx r comp
        else none
      let pick :=
        match c1, c2 with
        | some d1, some d2 =>
          if d2.decomp.width > d1.decomp.width ||
              (d2.decomp.width == d1.decomp.width &&
                d2.decomp.expr.length < d1.decomp.expr.length) then some d2
          else some d1
        | some d1, none => some d1
        | none, some d2 => some d2
        | none, none => none
      match pick with
      | some d => acc.push d
      | none => acc
  -- Discover Form 1 binary decompositions from linear rows.
  let decomps :=
    foldIdx rows.rows decomps fun acc q r ↦
      if excluded[r]?.getD false then acc
      else
        match Opt.linearForm? (Opt.canonical q.A) (Opt.canonical q.B) q.C with
        | none => acc
        | some Lr =>
          let Lrc := Opt.canonical Lr
          if Lrc.length < 2 then acc
          else
            match tryForm1Decomp useRows singleBitRow r Lrc with
            | some d => acc.push d
            | none => acc
  let idx := { idx with decomps := decomps }
  -- Run up to four bound propagation sweeps.
  go rows.rows excluded idx 4
where
  go (rowArr : Array (NormalQuadratic p)) (excluded : Array Bool) (idx : IntervalIndex p) :
      ℕ → IntervalIndex p
    | 0 => idx
    | fuel + 1 =>
      let (idx, changed) := propagateIntervalPass rowArr excluded idx
      if changed then go rowArr excluded idx fuel else idx

end Clap.Opt.Inline
