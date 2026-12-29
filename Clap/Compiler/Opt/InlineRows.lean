import Clap.Compiler.Opt.Interval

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

/-- Coefficient of wire `w` in linear form `a`, or zero when absent. -/
def coeffOfWire (a : Coefficients p) (w : ℕ) : ZMod p :=
  match a.find? (·.1 == w) with
  | some (_, c) => c
  | none => 0

/-- Check whether `(A'_h, B'_h)` matches a common-factor merge of `(F₁, C₁)` and `(F₂, C₂)`. -/
def checkQuadFactorPair (scale_d : ZMod p) (A'_h B'_h F₁ F₂ : Coefficients p)
    (u₁ u₂ : ZMod p) (C₁ C₂ : Coefficients p) : Bool :=
  let _ : Mul (ZMod p) := inferInstance
  if F₁.isEmpty || !coeffsEq F₁ F₂ then false
  else
    let G := Opt.canonical
      (Opt.scaled (Opt.inv u₁) C₁ ++ Opt.scaled (scale_d * Opt.inv u₂) C₂)
    if G.isEmpty then A'_h.isEmpty || B'_h.isEmpty
    else (coeffsEq A'_h F₁ && coeffsEq B'_h G) || (coeffsEq B'_h F₁ && coeffsEq A'_h G)

/-- Verified width-unlimited distributive inline merging row `d` into row `j` across wire `y`. -/
def applyDistributiveInline (rows : Rows p) (y d j : ℕ) (q' : NormalQuadratic p) :
    Option (Rows p × RowsOrigin) :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  let m := rows.rows.size
  if !(d < m && j < m && d != j && rows.numInputs < y && y < rows.numWires) then none
  else
    match rows.rows[d]?, rows.rows[j]? with
    | some qd, some qj =>
      if !(Poly4.isCanonicalOver rows.numWires q'.A &&
          Poly4.isCanonicalOver rows.numWires q'.B &&
          Poly4.isCanonicalOver rows.numWires q'.C &&
          !rowMentions y q') then none
      else if qd.A.any (·.1 == y) || qd.B.any (·.1 == y) ||
          qj.A.any (·.1 == y) || qj.B.any (·.1 == y) then none
      else
        let okUnused := foldRange 0 m true fun ok i ↦
          if !ok || i == d || i == j then ok
          else match rows.rows[i]? with
            | some qi => !rowMentions y qi
            | none => false
        if !okUnused then none
        else
          let cAd := Opt.canonical qd.A
          let cBd := Opt.canonical qd.B
          let cCd := Opt.canonical qd.C
          let cAj := Opt.canonical qj.A
          let cBj := Opt.canonical qj.B
          let cCj := Opt.canonical qj.C
          let c_y := coeffOfWire cCd y
          let d_y := coeffOfWire cCj y
          if !(c_y.val != 0 && d_y.val != 0) then none
          else
            let scale_d := -(d_y * Opt.inv c_y)
            let (a_d0, A_dh) := Opt.splitConst cAd
            let (b_d0, B_dh) := Opt.splitConst cBd
            let L_qd := Opt.quadRHS a_d0 A_dh b_d0 B_dh cCd
            let (a_j0, A_jh) := Opt.splitConst cAj
            let (b_j0, B_jh) := Opt.splitConst cBj
            let L_qj := Opt.quadRHS a_j0 A_jh b_j0 B_jh cCj
            let (a'_0, A'_h) := Opt.splitConst q'.A
            let (b'_0, B'_h) := Opt.splitConst q'.B
            let L_q' := Opt.quadRHS a'_0 A'_h b'_0 B'_h q'.C
            if !(Opt.canonical (L_q' ++ Opt.negated (L_qj ++ Opt.scaled scale_d L_qd))).isEmpty then
              none
            else
              let (Am_j, uA_j) := Opt.monic A_jh
              let (Bm_j, uB_j) := Opt.monic B_jh
              let (Am_d, uA_d) := Opt.monic A_dh
              let (Bm_d, uB_d) := Opt.monic B_dh
              if !(uA_j.val != 0 && uB_j.val != 0 && uA_d.val != 0 && uB_d.val != 0) then none
              else
                let okQuad :=
                  checkQuadFactorPair scale_d A'_h B'_h Am_j Am_d uA_j uA_d B_jh B_dh ||
                  checkQuadFactorPair scale_d A'_h B'_h Am_j Bm_d uA_j uB_d B_jh A_dh ||
                  checkQuadFactorPair scale_d A'_h B'_h Bm_j Am_d uB_j uA_d A_jh B_dh ||
                  checkQuadFactorPair scale_d A'_h B'_h Bm_j Bm_d uB_j uB_d A_jh A_dh
                if !okQuad then none
                else
                  let updated := rows.rows.setIfInBounds j q'
                  let kept := foldRange 0 m (.emptyWithCapacity (m - 1)) fun out i ↦
                    if i == d then out else out.push i
                  some (Rows.select { rows with rows := updated } kept)
    | _, _ => none

/-- Extract nonzero coefficient `k` on `target` and the opposite factor from `(cA, cB)`. -/
def extractSingleWireFactor? (target : ℕ) (cA cB : Coefficients p) :
    Option (ZMod p × Coefficients p) :=
  match cA with
  | [(w, k)] =>
    if w == target && k.val != 0 then some (k, cB)
    else match cB with
      | [(w2, k2)] => if w2 == target && k2.val != 0 then some (k2, cA) else none
      | _ => none
  | _ =>
    match cB with
    | [(w, k)] => if w == target && k.val != 0 then some (k, cA) else none
    | _ => none

/-- Verified in-place rewrite of row `j` when linear row `r` forces a factor of `j` to zero. -/
def applyZeroFactorRewrite (rows : Rows p) (j r : ℕ) : Option (Rows p × RowsOrigin) :=
  if !(0 < rows.numWires && r != j) then none
  else
    match rows.rows[j]?, rows.rows[r]? with
    | some qj, some qr =>
      match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
      | none => none
      | some Lr =>
        let Lc := Opt.canonical Lr
        if Lc.isEmpty then none
        else
          let kLm := Opt.key (Opt.monic Lc).1
          let hitA := Opt.key (Opt.monic (Opt.canonical qj.A)).1 == kLm
          let hitB := Opt.key (Opt.monic (Opt.canonical qj.B)).1 == kLm
          let cCan := Opt.canonical qj.C
          if (hitA || hitB) && Poly4.isCanonicalOver rows.numWires cCan then
            let q' : NormalQuadratic p := ⟨cCan, [(0, 1)], []⟩
            some ({ rows with rows := rows.rows.setIfInBounds j q' }, .id)
          else none
    | _, _ => none

/-- Verified in-place rewrite of row `j` modulo linear row `r` with linear multiplier `M`. -/
def applyModLinearRewrite (rows : Rows p) (j r : ℕ) (M : Poly4 p) (q' : NormalQuadratic p) :
    Option (Rows p × RowsOrigin) :=
  if r == j then none
  else
    match rows.rows[j]?, rows.rows[r]? with
    | some qj, some qr =>
      match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
      | none => none
      | some Lr =>
        let fr := Poly4.ofCoeffs (Opt.canonical Lr)
        if !fr.isEmpty && Poly4.maxDeg M ≤ 1 &&
            Poly4.isCanonicalOver rows.numWires q'.A &&
            Poly4.isCanonicalOver rows.numWires q'.B &&
            Poly4.isCanonicalOver rows.numWires q'.C &&
            (Poly4.sub (Poly4.ofQuadratic q')
              (Poly4.sub (Poly4.ofQuadratic qj) (Poly4.mulRaw M fr))).isEmpty then
          some ({ rows with rows := rows.rows.setIfInBounds j q' }, .id)
        else none
    | _, _ => none

/-- Verified drop of row `d` when single-use wire `v` multiplies a factor with zero `C`. -/
def applyDeadZeroFactor (rows : Rows p) (d v : ℕ) : Option (Rows p × RowsOrigin) :=
  if !(rows.numInputs < v && v < rows.numWires) then none
  else
    match rows.rows[d]? with
    | none => none
    | some qd =>
      if !Opt.isZeroForm (Opt.canonical qd.C) then none
      else
        match extractSingleWireFactor? v (Opt.canonical qd.A) (Opt.canonical qd.B) with
        | none => none
        | some (_, E) =>
          if E.any (·.1 == v) then none
          else
            let m := rows.rows.size
            let okUnused := foldRange 0 m true fun ok i ↦
              if !ok || i == d then ok
              else match rows.rows[i]? with
                | some qi => !rowMentions v qi
                | none => false
            if !okUnused then none
            else
              let kept := foldRange 0 m (.emptyWithCapacity (m - 1)) fun out i ↦
                if i == d then out else out.push i
              some (Rows.select rows kept)

/-- Verified drop of row `d` when single-use wire `v` appears only in its linear part. -/
def applyDeadFreeRow (rows : Rows p) (d v : ℕ) :
    Option ((Rows p × RowsOrigin) × NormalQuadratic p) :=
  if !(rows.numInputs < v && v < rows.numWires) then none
  else
    match rows.rows[d]? with
    | none => none
    | some qd =>
      let cA := Opt.canonical qd.A
      let cB := Opt.canonical qd.B
      let okFree :=
        match Opt.linearForm? cA cB qd.C with
        | some L => (Opt.canonical L).any fun (i, c) ↦ i == v && c.val != 0
        | none =>
          (Opt.canonical qd.C).any (fun (i, c) ↦ i == v && c.val != 0) &&
          !(cA.any (·.1 == v)) && !(cB.any (·.1 == v))
      if !okFree then none
      else
        let m := rows.rows.size
        let okUnused := foldRange 0 m true fun ok i ↦
          if !ok || i == d then ok
          else match rows.rows[i]? with
            | some qi => !rowMentions v qi
            | none => false
        if !okUnused then none
        else
          let kept := foldRange 0 m (.emptyWithCapacity (m - 1)) fun out i ↦
            if i == d then out else out.push i
          some (Rows.select rows kept, qd)

/-- Update witness wire values for reconstructed binary decomposition bit slots. -/
def applyBitSlots (v : ℕ) (w : ℕ → ZMod p) : List (ℕ × ℕ) → (ℕ → ZMod p)
  | [] => w
  | (wire, t) :: rest =>
    Function.update (applyBitSlots v w rest) wire (((v / 2 ^ t % 2 : ℕ)) : ZMod p)

/-- One logged witness reconstruction step for a dropped row or pair of rows. -/
inductive BackStep (p : ℕ) where
  | wirePoly (wire : ℕ) (rhs : Poly4 p)
  | freeRow (wire : ℕ) (row : NormalQuadratic p)
  | zeroWire (wire : ℕ)
  | deadIsZero (inv flag : ℕ) (expr : Coefficients p) (kInv kFlag : ZMod p)
  | nonzeroInv (inv : ℕ) (expr rhs : Coefficients p) (kInv : ZMod p)
  | deadNum2bits (bitSlots : Array (ℕ × ℕ)) (expr : Coefficients p)

/-- Reconstruct wire values for one logged elimination step. -/
def BackStep.apply (step : BackStep p) (w : ℕ → ZMod p) : ℕ → ZMod p :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Sub (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  match step with
  | .wirePoly y P => Function.update w y (Poly4.eval w P)
  | .freeRow v q =>
    let valAt (x : ZMod p) : ZMod p :=
      let w' := Function.update w v x
      evalCoeffs w' q.A * evalCoeffs w' q.B - evalCoeffs w' q.C
    let f0 := valAt 0
    Function.update w v (f0 * Opt.inv (f0 - valAt 1))
  | .zeroWire v => Function.update w v 0
  | .deadIsZero inv o E k₁ k₂ =>
    let e := evalCoeffs w E
    if e.val == 0 then Function.update (Function.update w o 1) inv 0
    else Function.update (Function.update w o 0) inv ((-k₂) * Opt.inv (k₁ * e))
  | .nonzeroInv inv E C k₁ =>
    Function.update w inv (evalCoeffs w C * Opt.inv (k₁ * evalCoeffs w E))
  | .deadNum2bits bitSlots E =>
    applyBitSlots (evalCoeffs w E).val w bitSlots.toList

/-- Verified drop of an unused `isZero` row pair `(r₁, r₂)` on wires `(inv, o)`. -/
def applyDeadIsZero (rows : Rows p) (r₁ r₂ inv o : ℕ) :
    Option ((Rows p × RowsOrigin) × BackStep p) :=
  let _ : Add (ZMod p) := inferInstance
  let _ : Mul (ZMod p) := inferInstance
  if !(r₁ != r₂ && rows.numInputs < inv && inv < rows.numWires &&
      rows.numInputs < o && o < rows.numWires && inv != o) then none
  else
    match rows.rows[r₁]?, rows.rows[r₂]? with
    | some q₁, some q₂ =>
      if !Opt.isZeroForm (Opt.canonical q₂.C) then none
      else
        match extractSingleWireFactor? o (Opt.canonical q₂.A) (Opt.canonical q₂.B),
              extractSingleWireFactor? inv (Opt.canonical q₁.A) (Opt.canonical q₁.B) with
        | some (_, E), some (k₁, E₁) =>
          if E.isEmpty ||
              E.any (fun (u, _) ↦ u == inv || u == o) ||
              E₁.any (fun (u, _) ↦ u == inv || u == o) then none
          else
            let (Em, uE) := Opt.monic E
            let (E₁m, uE₁) := Opt.monic E₁
            if !(uE.val != 0 && uE₁.val != 0 && Opt.key E₁m == Opt.key Em) then none
            else
              match Opt.canonical q₁.C with
              | [(w0, c0), (wo, k₂)] =>
                if !(w0 == 0 && wo == o && k₂.val != 0 && (c0 + k₂).val == 0) then none
                else
                  let m := rows.rows.size
                  let okUnused := foldRange 0 m true fun ok i ↦
                    if !ok || i == r₁ || i == r₂ then ok
                    else match rows.rows[i]? with
                      | some qi => !rowMentions inv qi && !rowMentions o qi
                      | none => false
                  if !okUnused then none
                  else
                    let kept := foldRange 0 m (.emptyWithCapacity (m - 2)) fun out i ↦
                      if i == r₁ || i == r₂ then out else out.push i
                    let k₁Eff := k₁ * uE * Opt.inv uE₁
                    some (Rows.select rows kept, .deadIsZero inv o E k₁Eff k₂)
              | _ => none
        | _, _ => none
    | _, _ => none

/-- Log of committed witness reconstruction steps. -/
abbrev InlineLog (p : ℕ) := Array (BackStep p)

/-- Running state of the post-lowering inline pass. -/
abbrev InlineState (p : ℕ) := (Rows p × RowsOrigin) × InlineLog p

/-- Apply a verified row rewrite to `st`, reporting whether it committed. -/
def stepRowRewrite (st : InlineState p) (j : ℕ) (cert : FactCert p) (q' : NormalQuadratic p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyRowRewrite cur j cert q' with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified zero-factor rewrite to `st`, reporting whether it committed. -/
def stepZeroFactorRewrite (st : InlineState p) (j r : ℕ) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyZeroFactorRewrite cur j r with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified modulo-linear rewrite to `st`, reporting whether it committed. -/
def stepModLinearRewrite (st : InlineState p) (j r : ℕ) (M : Poly4 p) (q' : NormalQuadratic p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyModLinearRewrite cur j r M q' with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified wire inline to `st`, logging `.wirePoly y P_y` on commit. -/
def stepWireInline (st : InlineState p) (y d : ℕ) (P_y : Poly4 p) (cert : FactCert p)
    (repls : Array (ℕ × NormalQuadratic p)) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyWireInline cur y d P_y cert repls with
  | some (next, origStep) => (((next, orig.andThen origStep), log.push (.wirePoly y P_y)), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified distributive inline to `st`, logging `.freeRow y qd` on commit. -/
def stepDistributiveInline (st : InlineState p) (y d j : ℕ) (q' : NormalQuadratic p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match cur.rows[d]?, applyDistributiveInline cur y d j q' with
  | some qd, some (next, origStep) =>
    (((next, orig.andThen origStep), log.push (.freeRow y qd)), true)
  | _, _ => (((cur, orig), log), false)

/-- Apply a verified dead zero-factor row drop to `st`, logging `.zeroWire v` on commit. -/
def stepDeadZeroFactor (st : InlineState p) (d v : ℕ) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyDeadZeroFactor cur d v with
  | some (next, origStep) => (((next, orig.andThen origStep), log.push (.zeroWire v)), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified dead affine row drop to `st`, logging `.freeRow v qd` on commit. -/
def stepDeadFreeRow (st : InlineState p) (d v : ℕ) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyDeadFreeRow cur d v with
  | some ((next, origStep), qd) => (((next, orig.andThen origStep), log.push (.freeRow v qd)), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified dead `isZero` pair drop to `st`, logging its reconstruction step on commit. -/
def stepDeadIsZero (st : InlineState p) (r₁ r₂ inv o : ℕ) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyDeadIsZero cur r₁ r₂ inv o with
  | some ((next, origStep), step) => (((next, orig.andThen origStep), log.push step), true)
  | none => (((cur, orig), log), false)

/-- Check whether `E` or its negation has a strictly positive verified lower bound. -/
def hasNonzeroBound (bounds : BoundsMap) (E : Coefficients p) : Bool :=
  let Ec := Opt.canonical E
  let pos := match bounds[Opt.key Ec]? with | some (lo, _) => 0 < lo | none => false
  pos || match bounds[Opt.key (Opt.negated Ec)]? with | some (lo, _) => 0 < lo | none => false

/-- Check whether `D` equals some canonical digit at index at least `w'`. -/
def hasHighDigit (D : Coefficients p) (w' : ℕ) : ℕ → List (Coefficients p) → Bool
  | _, [] => false
  | t, dt :: rest =>
    (w' ≤ t && coeffsEq D (Opt.canonical dt)) || hasHighDigit D w' (t + 1) rest

/-- Verified in-place strengthening of a bit-form row whose linear form vanishes. -/
def applyBitFormZero (rows : Rows p) (j : ℕ) (D : Coefficients p) (cert : IntervalCert p)
    (decomp? : Option (BinDecomp p × ℕ)) : Option (Rows p × RowsOrigin) :=
  if !(0 < rows.numWires && !D.isEmpty && Poly4.isCanonicalOver rows.numWires D) then none
  else
    match rows.rows[j]? with
    | none => none
    | some qj =>
      if !isBitFormRow qj D then none
      else
        let emptyExcl := Array.replicate rows.rows.size false
        let bounds := evalIntervalCert rows.rows emptyExcl cert
        let directZero :=
          match bounds[Opt.key D]? with
          | some (0, 0) => true
          | _ => false
        let decompZero :=
          match decomp? with
          | none => false
          | some (decomp, w') =>
            checkBinDecomp rows.rows emptyExcl bounds decomp &&
            (match bounds[Opt.key (Opt.canonical decomp.expr)]? with
              | some (_, hi) => hi < 2 ^ w'
              | none => false) &&
            hasHighDigit D w' 0 decomp.digits.toList
        if directZero || decompZero then
          let q' : NormalQuadratic p := ⟨D, [(0, 1)], []⟩
          some ({ rows with rows := rows.rows.setIfInBounds j q' }, .id)
        else none

/-- Verified in-place strengthening of a zero-product row when one factor is provably nonzero. -/
def applyNonzeroFactorZero (rows : Rows p) (j : ℕ) (cert : IntervalCert p) :
    Option (Rows p × RowsOrigin) :=
  if !(0 < rows.numWires) then none
  else
    match rows.rows[j]? with
    | none => none
    | some qj =>
      if !Opt.isZeroForm (Opt.canonical qj.C) then none
      else
        let cA := Opt.canonical qj.A
        let cB := Opt.canonical qj.B
        let bounds := evalIntervalCert rows.rows (Array.replicate rows.rows.size false) cert
        if !cA.isEmpty && Poly4.isCanonicalOver rows.numWires cA && hasNonzeroBound bounds cB then
          some ({ rows with rows := rows.rows.setIfInBounds j ⟨cA, [(0, 1)], []⟩ }, .id)
        else if !cB.isEmpty && Poly4.isCanonicalOver rows.numWires cB &&
            hasNonzeroBound bounds cA then
          some ({ rows with rows := rows.rows.setIfInBounds j ⟨cB, [(0, 1)], []⟩ }, .id)
        else none

/-- Verified drop of a single-use inverse row whose opposite factor is provably nonzero. -/
def applyDeadNonzeroInv (rows : Rows p) (d inv : ℕ) (cert : IntervalCert p) :
    Option ((Rows p × RowsOrigin) × BackStep p) :=
  if !(rows.numInputs < inv && inv < rows.numWires) then none
  else
    match rows.rows[d]? with
    | none => none
    | some qd =>
      let C := Opt.canonical qd.C
      if C.any (·.1 == inv) then none
      else
        match extractSingleWireFactor? inv (Opt.canonical qd.A) (Opt.canonical qd.B) with
        | none => none
        | some (k₁, E) =>
          if E.any (·.1 == inv) then none
          else
            let m := rows.rows.size
            let okUnused := foldRange 0 m true fun ok i ↦
              if !ok || i == d then ok
              else match rows.rows[i]? with
                | some qi => !rowMentions inv qi
                | none => false
            if !okUnused then none
            else
              let excluded := (Array.replicate m false).setIfInBounds d true
              let bounds := evalIntervalCert rows.rows excluded cert
              if !hasNonzeroBound bounds E then none
              else
                let kept := foldRange 0 m (.emptyWithCapacity (m - 1)) fun out i ↦
                  if i == d then out else out.push i
                some (Rows.select rows kept, .nonzeroInv inv E C k₁)

/-- Build an exclusion mask from pairwise distinct in-bounds dropped row indices. -/
def buildExcludedMask (m : ℕ) (droppedRows : Array ℕ) : Option (Array Bool) :=
  let (ok, ex) :=
    foldIdx droppedRows (true, Array.replicate m false) fun (ok, ex) r _ ↦
      if !ok then (false, ex)
      else if r < m && !(ex[r]?.getD true) then (true, ex.setIfInBounds r true)
      else (false, ex)
  if ok then some ex else none

/-- Check that bit slots are auxiliary, pairwise distinct, in width range and absent from `exprC`. -/
def checkBitSlots (numInputs numWires width : ℕ) (exprC : Coefficients p) (seen : List ℕ) :
    List (ℕ × ℕ) → Bool
  | [] => true
  | (wire, t) :: rest =>
    numInputs < wire && wire < numWires && t < width && !seen.contains wire &&
    !(exprC.any (·.1 == wire)) && checkBitSlots numInputs numWires width exprC (wire :: seen) rest

/-- Check that bit slots match single-wire binary digits starting at index `t`. -/
def checkForm1Slots : ℕ → List (ℕ × ℕ) → List (Coefficients p) → Bool
  | _, [], [] => true
  | t, (wire, ts) :: bs, D :: ds =>
    ts == t && coeffsEq (Opt.canonical D) [(wire, (1 : ZMod p))] && checkForm1Slots (t + 1) bs ds
  | _, _, _ => false

/-- Check Form 2 bit slots around eliminated digit `k` and return its canonical digit form. -/
def checkForm2Slots : ℕ → ℕ → List (ℕ × ℕ) → List (Coefficients p) → Option (Coefficients p)
  | _, _, _, [] => none
  | t, k, bs, D :: ds =>
    if t == k then
      if checkForm1Slots (t + 1) bs ds then some (Opt.canonical D) else none
    else
      match bs with
      | (wire, ts) :: bs' =>
        if ts == t && coeffsEq (Opt.canonical D) [(wire, (1 : ZMod p))] then
          checkForm2Slots (t + 1) k bs' ds
        else none
      | [] => none

/-- Verified drop of a redundant Form 1 or Form 2 `num2bits` gate. -/
def applyDeadNum2bits (rows : Rows p) (droppedRows : Array ℕ) (bitSlots : Array (ℕ × ℕ))
    (decomp : BinDecomp p) (elimIdx? : Option ℕ) (cert : IntervalCert p) :
    Option ((Rows p × RowsOrigin) × BackStep p) :=
  let m := rows.rows.size
  let exprC := Opt.canonical decomp.expr
  let sumD := decompSum decomp
  if !(2 ^ decomp.width ≤ p && decomp.digits.size == decomp.width) then none
  else if !checkBitSlots rows.numInputs rows.numWires decomp.width exprC [] bitSlots.toList then
    none
  else
    match buildExcludedMask m droppedRows with
    | none => none
    | some excluded =>
      let okKept := foldRange 0 m true fun ok i ↦
        if !ok || excluded[i]?.getD false then ok
        else match rows.rows[i]? with
          | some qi => !(bitSlots.toList.any fun (w, _) ↦ rowMentions w qi)
          | none => false
      if !okKept then none
      else
        let okShape : Bool :=
          match elimIdx? with
          | none =>
            checkForm1Slots 0 bitSlots.toList decomp.digits.toList &&
            foldIdx droppedRows true fun ok r _ ↦
              if !ok then false
              else match rows.rows[r]? with
                | none => false
                | some qr =>
                  (bitSlots.toList.any fun (w, _) ↦ isBitFormRow qr [(w, (1 : ZMod p))]) ||
                  match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
                  | some Lr =>
                    coeffsProportional (Opt.canonical Lr) (Opt.canonical (sumD ++ Opt.negated exprC))
                  | none => false
          | some k =>
            match checkForm2Slots 0 k bitSlots.toList decomp.digits.toList with
            | none => false
            | some Dk =>
              k < decomp.width && coeffsEq exprC sumD &&
              foldIdx droppedRows true fun ok r _ ↦
                if !ok then false
                else match rows.rows[r]? with
                  | none => false
                  | some qr =>
                    (bitSlots.toList.any fun (w, _) ↦ isBitFormRow qr [(w, (1 : ZMod p))]) ||
                    isBitFormRow qr Dk
        if !okShape then none
        else
          let bounds := evalIntervalCert rows.rows excluded cert
          match bounds[Opt.key exprC]? with
          | some (_, hi) =>
            if hi < 2 ^ decomp.width then
              let kept := foldRange 0 m (.emptyWithCapacity m) fun out i ↦
                if excluded[i]?.getD false then out else out.push i
              some (Rows.select rows kept, .deadNum2bits bitSlots exprC)
            else none
          | none => none

/-- Apply a verified bit-form zero strengthening to `st`, reporting whether it committed. -/
def stepBitFormZero (st : InlineState p) (j : ℕ) (D : Coefficients p) (cert : IntervalCert p)
    (decomp? : Option (BinDecomp p × ℕ)) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyBitFormZero cur j D cert decomp? with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified nonzero-factor strengthening to `st`, reporting whether it committed. -/
def stepNonzeroFactorZero (st : InlineState p) (j : ℕ) (cert : IntervalCert p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyNonzeroFactorZero cur j cert with
  | some (next, origStep) => (((next, orig.andThen origStep), log), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified dead nonzero-inverse drop to `st`, logging its reconstruction step on commit. -/
def stepDeadNonzeroInv (st : InlineState p) (d inv : ℕ) (cert : IntervalCert p) :
    InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyDeadNonzeroInv cur d inv cert with
  | some ((next, origStep), step) => (((next, orig.andThen origStep), log.push step), true)
  | none => (((cur, orig), log), false)

/-- Apply a verified dead `num2bits` drop to `st`, logging its reconstruction step on commit. -/
def stepDeadNum2bits (st : InlineState p) (droppedRows : Array ℕ) (bitSlots : Array (ℕ × ℕ))
    (decomp : BinDecomp p) (elimIdx? : Option ℕ) (cert : IntervalCert p) : InlineState p × Bool :=
  let ((cur, orig), log) := st
  match applyDeadNum2bits cur droppedRows bitSlots decomp elimIdx? cert with
  | some ((next, origStep), step) => (((next, orig.andThen origStep), log.push step), true)
  | none => (((cur, orig), log), false)

/-- Look up wire `i` in `overrides`, falling back to `w i`. -/
def lookupOverride (overrides : List (ℕ × ZMod p)) (w : ℕ → ZMod p) (i : ℕ) : ZMod p :=
  match overrides.find? (·.1 == i) with
  | some (_, val) => val
  | none => w i

/-- Prepend reconstructed bit slot wire overrides matching `applyBitSlots`. -/
def prependBitSlotOverrides (v : ℕ) : List (ℕ × ℕ) → List (ℕ × ZMod p) → List (ℕ × ZMod p)
  | [], ov => ov
  | (wire, t) :: rest, ov =>
    (wire, (((v / 2 ^ t % 2 : ℕ)) : ZMod p)) :: prependBitSlotOverrides v rest ov

/-- Prepend wire updates for `step` onto `overrides` evaluated on the current assignment. -/
def BackStep.stepOverrides (step : BackStep p) (w : ℕ → ZMod p)
    (overrides : List (ℕ × ZMod p)) : List (ℕ × ZMod p) :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Sub (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  let cur := lookupOverride overrides w
  match step with
  | .wirePoly y P => (y, Poly4.eval cur P) :: overrides
  | .freeRow v q =>
    let w0 := lookupOverride ((v, 0) :: overrides) w
    let f0 := evalCoeffs w0 q.A * evalCoeffs w0 q.B - evalCoeffs w0 q.C
    let w1 := lookupOverride ((v, 1) :: overrides) w
    let f1 := evalCoeffs w1 q.A * evalCoeffs w1 q.B - evalCoeffs w1 q.C
    (v, f0 * Opt.inv (f0 - f1)) :: overrides
  | .zeroWire v => (v, 0) :: overrides
  | .deadIsZero inv o E k₁ k₂ =>
    let e := evalCoeffs cur E
    if e.val == 0 then (inv, 0) :: (o, 1) :: overrides
    else (inv, (-k₂) * Opt.inv (k₁ * e)) :: (o, 0) :: overrides
  | .nonzeroInv inv E C k₁ =>
    (inv, evalCoeffs cur C * Opt.inv (k₁ * evalCoeffs cur E)) :: overrides
  | .deadNum2bits bitSlots E =>
    prependBitSlotOverrides (evalCoeffs cur E).val bitSlots.toList overrides

/-- Accumulate reversed log wire overrides in a strict list accumulator. -/
def evalOverrides (log : InlineLog p) (w : ℕ → ZMod p) : List (ℕ × ZMod p) :=
  foldRange 0 log.size [] fun ov k ↦
    match log[log.size - 1 - k]? with
    | some step => step.stepOverrides w ov
    | none => ov

/-- Replay logged elimination steps in reverse order to reconstruct a witness. -/
@[inline] def applyBack (log : InlineLog p) (w : ℕ → ZMod p) : ℕ → ZMod p :=
  lookupOverride (evalOverrides log w) w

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

/-- Construct a candidate merged row when `qd` and `qj` share a monic homogeneous factor across `y`. -/
def planDistributiveInline? (y : ℕ) (qd qj : NormalQuadratic p) : Option (NormalQuadratic p) :=
  let _ : Mul (ZMod p) := inferInstance
  let _ : Neg (ZMod p) := inferInstance
  if qd.A.any (·.1 == y) || qd.B.any (·.1 == y) ||
      qj.A.any (·.1 == y) || qj.B.any (·.1 == y) then none
  else
    let cAd := Opt.canonical qd.A
    let cBd := Opt.canonical qd.B
    let cCd := Opt.canonical qd.C
    let cAj := Opt.canonical qj.A
    let cBj := Opt.canonical qj.B
    let cCj := Opt.canonical qj.C
    if (Opt.linearForm? cAd cBd cCd).isSome || (Opt.linearForm? cAj cBj cCj).isSome then none
    else
      let c_y := coeffOfWire cCd y
      let d_y := coeffOfWire cCj y
      if !(c_y.val != 0 && d_y.val != 0) then none
      else
        let scale_d := -(d_y * Opt.inv c_y)
        let (a_d0, A_dh) := Opt.splitConst cAd
        let (b_d0, B_dh) := Opt.splitConst cBd
        let L_qd := Opt.quadRHS a_d0 A_dh b_d0 B_dh cCd
        let (a_j0, A_jh) := Opt.splitConst cAj
        let (b_j0, B_jh) := Opt.splitConst cBj
        let L_qj := Opt.quadRHS a_j0 A_jh b_j0 B_jh cCj
        if A_dh.isEmpty || B_dh.isEmpty || A_jh.isEmpty || B_jh.isEmpty then none
        else
          let (Am_j, uA_j) := Opt.monic A_jh
          let (Bm_j, uB_j) := Opt.monic B_jh
          let (Am_d, uA_d) := Opt.monic A_dh
          let (Bm_d, uB_d) := Opt.monic B_dh
          if !(uA_j.val != 0 && uB_j.val != 0 && uA_d.val != 0 && uB_d.val != 0) then none
          else
            let match? : Option (Coefficients p × Coefficients p × ZMod p) :=
              if coeffsEq Am_j Am_d then
                some (Am_j, Opt.canonical
                  (Opt.scaled (Opt.inv uA_j) B_jh ++ Opt.scaled (scale_d * Opt.inv uA_d) B_dh),
                  a_j0 * uA_j)
              else if coeffsEq Am_j Bm_d then
                some (Am_j, Opt.canonical
                  (Opt.scaled (Opt.inv uA_j) B_jh ++ Opt.scaled (scale_d * Opt.inv uB_d) A_dh),
                  a_j0 * uA_j)
              else if coeffsEq Bm_j Am_d then
                some (Bm_j, Opt.canonical
                  (Opt.scaled (Opt.inv uB_j) A_jh ++ Opt.scaled (scale_d * Opt.inv uA_d) B_dh),
                  b_j0 * uB_j)
              else if coeffsEq Bm_j Bm_d then
                some (Bm_j, Opt.canonical
                  (Opt.scaled (Opt.inv uB_j) A_jh ++ Opt.scaled (scale_d * Opt.inv uB_d) A_dh),
                  b_j0 * uB_j)
              else none
            match match? with
            | none => none
            | some (F, G, α) =>
              let L_target := Opt.canonical (L_qj ++ Opt.scaled scale_d L_qd)
              if L_target.any (·.1 == y) then none
              else if G.isEmpty then some ⟨Opt.negated L_target, [(0, 1)], []⟩
              else
                let base : NormalQuadratic p := ⟨F, G, L_target⟩
                if α.val == 0 then some base
                else
                  let shifted : NormalQuadratic p :=
                    ⟨(0, α) :: F, G, Opt.canonical (Opt.scaled α G ++ L_target)⟩
                  some (if Poly4.rowTerms shifted < Poly4.rowTerms base then shifted else base)

/-- Attempt a distributive inline across one auxiliary wire during a sweep. -/
def distributiveInlineStep (numInputs : ℕ) (useRows : Array (Array ℕ)) (mulUses : Array ℕ)
    (acc : InlineState p × Array (Option ℕ) × Array Bool × Bool) (idx : ℕ) :
    InlineState p × Array (Option ℕ) × Array Bool × Bool :=
  let (st, origToCur, rowTouched, changed) := acc
  let y := numInputs + 1 + idx
  let rs := useRows[y]?.getD #[]
  if rs.size != 2 || mulUses[y]?.getD 0 != 0 then (st, origToCur, rowTouched, changed)
  else
    match rs[0]?, rs[1]? with
    | some r₀, some r₁ =>
      if r₀ == r₁ || rowTouched[r₀]?.getD true || rowTouched[r₁]?.getD true then
        (st, origToCur, rowTouched, changed)
      else
        match origToCur[r₀]?.join, origToCur[r₁]?.join with
        | some dCur, some jCur =>
          if dCur == jCur then (st, origToCur, rowTouched, changed)
          else
            match st.1.1.rows[dCur]?, st.1.1.rows[jCur]? with
            | some qd, some qj =>
              match planDistributiveInline? y qd qj with
              | none => (st, origToCur, rowTouched, changed)
              | some q' =>
                let (st, committed) := stepDistributiveInline st y dCur jCur q'
                if !committed then (st, origToCur, rowTouched, changed)
                else
                  let rowTouched := (rowTouched.setIfInBounds r₀ true).setIfInBounds r₁ true
                  let origToCur := mapLoop origToCur fun opt ↦
                    match opt with
                    | none => none
                    | some r => if r == dCur then none else if r < dCur then some r else some (r - 1)
                  (st, origToCur, rowTouched, true)
            | _, _ => (st, origToCur, rowTouched, changed)
        | _, _ => (st, origToCur, rowTouched, changed)
    | _, _ => (st, origToCur, rowTouched, changed)

/-- Commit row-disjoint width-unlimited distributive merges across linear-only two-use wires. -/
def distributiveInlineRound (st : InlineState p) (useRows : Array (Array ℕ)) (mulUses : Array ℕ) :
    InlineState p × Bool :=
  let startRows := st.1.1
  let m := startRows.rows.size
  let nAux := startRows.numWires - (startRows.numInputs + 1)
  let origToCur : Array (Option ℕ) := Array.ofFn fun i : Fin m ↦ some i.val
  let rowTouched : Array Bool := Array.replicate m false
  let (st, _, _, changed) :=
    foldRange 0 nAux (st, origToCur, rowTouched, false)
      (distributiveInlineStep startRows.numInputs useRows mulUses)
  (st, changed)

/-- Last term of a linear form, which carries the largest wire index when canonical. -/
private def lastTerm? : Coefficients p → Option (ℕ × ZMod p)
  | [] => none
  | [t] => some t
  | _ :: rest => lastTerm? rest

/-- Reduce quadratic row `j` modulo the two-term linear equation for wire `w` when smaller. -/
def tryModLinearWire (twoTermMap : Std.HashMap ℕ (ℕ × Coefficients p × ZMod p)) (j : ℕ)
    (acc : InlineState p × Bool) (w : ℕ) : InlineState p × Bool :=
  let (st, changed) := acc
  let cur := st.1.1
  match cur.rows[j]?, twoTermMap[w]? with
  | some qj, some (r, L_w, invCw) =>
    let cA := Opt.canonical qj.A
    let cB := Opt.canonical qj.B
    if (Opt.linearForm? cA cB qj.C).isSome || qj.A.length * qj.B.length > maxPoly4Terms then
      (st, changed)
    else
      let α := coeffOfWire cA w
      let β := coeffOfWire cB w
      if α.val == 0 && β.val == 0 then (st, changed)
      else
        let _ : Mul (ZMod p) := inferInstance
        let _ : Neg (ZMod p) := inferInstance
        let A' := if α.val == 0 then cA else Opt.canonical (cA ++ Opt.scaled (-α) L_w)
        let B' := if β.val == 0 then cB else Opt.canonical (cB ++ Opt.scaled (-β) L_w)
        let cC := Opt.canonical qj.C
        let mA := if α.val == 0 then [] else Poly4.scale (α * invCw) (Poly4.ofCoeffs cB)
        let mB := if β.val == 0 then [] else Poly4.scale (β * invCw) (Poly4.ofCoeffs A')
        let M := Poly4.add mA mB
        let f' := Poly4.sub (Poly4.mulRaw (Poly4.ofCoeffs A') (Poly4.ofCoeffs B'))
          (Poly4.ofCoeffs cC)
        match Poly4.toRow? cur.numWires f' with
        | none => (st, changed)
        | some q' =>
          let becameLin :=
            (Opt.linearForm? (Opt.canonical q'.A) (Opt.canonical q'.B) q'.C).isSome
          if becameLin || Poly4.rowTerms q' < Poly4.rowTerms qj then
            let (st, ok) := stepModLinearRewrite st j r M q'
            (st, changed || ok)
          else (st, changed)
  | _, _ => (st, changed)

/-- Simplify quadratic row `j` using indexed implied-zero and two-term linear rows. -/
def simplifyImpliedZeroRowStep (zeroMap : Std.HashMap (List (ℕ × ℕ)) ℕ)
    (twoTermMap : Std.HashMap ℕ (ℕ × Coefficients p × ZMod p))
    (acc : InlineState p × Bool) (j : ℕ) : InlineState p × Bool :=
  let (st, changed) := acc
  match st.1.1.rows[j]? with
  | none => (st, changed)
  | some qj =>
    let cA := Opt.canonical qj.A
    let cB := Opt.canonical qj.B
    if (Opt.linearForm? cA cB qj.C).isSome then (st, changed)
    else
      let hit? :=
        zeroMap[Opt.key (Opt.monic cA).1]? <|> zeroMap[Opt.key (Opt.monic cB).1]?
      match hit? with
      | some r =>
        let (st, ok) := stepZeroFactorRewrite st j r
        (st, changed || ok)
      | none =>
        if twoTermMap.isEmpty || qj.A.length * qj.B.length > maxPoly4Terms then (st, changed)
        else
          let ws :=
            ((cA.map (·.1) ++ cB.map (·.1)).filter fun w ↦
              w > 0 && twoTermMap.contains w).eraseDups
          let (st, changed) := ws.foldl (tryModLinearWire twoTermMap j) (st, changed)
          match st.1.1.rows[j]? with
          | none => (st, changed)
          | some qj' =>
            let cA' := Opt.canonical qj'.A
            let cB' := Opt.canonical qj'.B
            if (Opt.linearForm? cA' cB' qj'.C).isSome then (st, changed)
            else
              match zeroMap[Opt.key (Opt.monic cA').1]? <|>
                    zeroMap[Opt.key (Opt.monic cB').1]? with
              | some r =>
                let (st, ok) := stepZeroFactorRewrite st j r
                (st, changed || ok)
              | none => (st, changed)

/-- Simplify quadratic rows whose factors vanish or reduce modulo alive linear rows. -/
def simplifyImpliedZeroRows (st : InlineState p) : InlineState p × Bool :=
  let cur := st.1.1
  let (zeroMap, twoTermMap) :=
    foldIdx cur.rows
      ((Std.HashMap.emptyWithCapacity 16 : Std.HashMap (List (ℕ × ℕ)) ℕ),
        (Std.HashMap.emptyWithCapacity 16 : Std.HashMap ℕ (ℕ × Coefficients p × ZMod p)))
      fun (zm, tm) qr r ↦
        match Opt.linearForm? (Opt.canonical qr.A) (Opt.canonical qr.B) qr.C with
        | none => (zm, tm)
        | some Lr =>
          let Lc := Opt.canonical Lr
          if Lc.isEmpty then (zm, tm)
          else
            let kL := Opt.key (Opt.monic Lc).1
            let zm := if zm.contains kL then zm else zm.insert kL r
            let tm :=
              if Lc.length ≤ 2 then
                match lastTerm? Lc with
                | some (w, cw) =>
                  if w > 0 && cw.val != 0 && !tm.contains w then
                    let invCw := Opt.inv cw
                    tm.insert w (r, Opt.scaled invCw Lc, invCw)
                  else tm
                | none => tm
              else tm
            (zm, tm)
  if zeroMap.isEmpty then (st, false)
  else foldRange 0 cur.rows.size (st, false) (simplifyImpliedZeroRowStep zeroMap twoTermMap)

/-- Narrow one binary decomposition when its expression fits in fewer than `width` bits. -/
def narrowDecompStep (idx : IntervalIndex p) (acc : InlineState p × Bool)
    (disc : DiscoveredDecomp p) (_ : ℕ) : InlineState p × Bool :=
  let (st, changed) := acc
  let dec := disc.decomp
  match idx.evalLinearBound dec.expr with
  | none => (st, changed)
  | some ((_, hi), exprCert) =>
    let w' := if hi == 0 then 0 else Nat.log2 hi + 1
    if !(w' < dec.width && hi < 2 ^ w') then (st, changed)
    else
      let digitRoots := dec.digits.toList.filterMap fun d ↦ idx.keyStep[Opt.key (Opt.canonical d)]?
      let initCert := (sliceIntervalCert idx.steps digitRoots) ++ exprCert
      let (st, _, ch) :=
        foldRange w' dec.width (st, initCert, changed) fun (st, cert, ch) t ↦
          match disc.digitRows[t]?, dec.digits[t]? with
          | some j, some dt =>
            let Dc := Opt.canonical dt
            let (st, ok) := stepBitFormZero st j Dc cert (some (dec, w'))
            let cert := if ok then cert.push (.linearComb (some j) Dc []) else cert
            (st, cert, ch || ok)
          | _, _ => (st, cert, ch)
      (st, ch)

/-- Simplify one bit-form row when its linear form or complement is bounded to zero. -/
def zeroBitFormStep (idx : IntervalIndex p) (acc : InlineState p × Bool)
    (entry : ℕ × Coefficients p) (_ : ℕ) : InlineState p × Bool :=
  let (st, changed) := acc
  let (r, D) := entry
  let Dc := Opt.canonical D
  let (st, ok1) :=
    match idx.evalLinearBound Dc with
    | some ((0, 0), cert) => stepBitFormZero st r Dc cert none
    | _ => (st, false)
  if ok1 then (st, true)
  else
    let comp := Opt.canonical ((0, 1) :: Opt.negated Dc)
    if comp.isEmpty then (st, changed)
    else
      match idx.evalLinearBound comp with
      | some ((0, 0), cert) =>
        let (st, ok2) := stepBitFormZero st r comp cert none
        (st, changed || ok2)
      | _ => (st, changed)

/-- Simplify one zero-product row when either factor is provably nonzero. -/
def nonzeroFactorStep (idx : IntervalIndex p) (acc : InlineState p × Bool) (j : ℕ) :
    InlineState p × Bool :=
  let (st, changed) := acc
  match st.1.1.rows[j]? with
  | none => (st, changed)
  | some qj =>
    let cA := Opt.canonical qj.A
    let cB := Opt.canonical qj.B
    if !Opt.isZeroForm (Opt.canonical qj.C) || (Opt.linearForm? cA cB qj.C).isSome then
      (st, changed)
    else
      let tryFactor (E : Coefficients p) : Option (IntervalCert p) :=
        match idx.evalLinearBound E with
        | some ((lo, _), cert) => if 0 < lo then some cert else none
        | none =>
          match idx.evalLinearBound (Opt.negated E) with
          | some ((lo, _), cert) => if 0 < lo then some cert else none
          | none => none
      let cert? := tryFactor cB <|> tryFactor cA
      match cert? with
      | none => (st, changed)
      | some cert =>
        let (st, ok) := stepNonzeroFactorZero st j cert
        (st, changed || ok)

/-- Narrow over-wide binary decompositions and resolve zero bit forms and nonzero products. -/
def simplifyIntervalRows (st : InlineState p) : InlineState p × Bool :=
  let startRows := st.1.1
  let m := startRows.rows.size
  let idx := discoverIntervals startRows (Array.replicate m false)
  let (st, c1) := foldIdx idx.decomps (st, false) (narrowDecompStep idx)
  let (st, c2) := foldIdx idx.bitFormRows (st, c1) (zeroBitFormStep idx)
  foldRange 0 m (st, c2) (nonzeroFactorStep idx)

/-- Drop one dead unit anchored on an auxiliary wire during a cleanup sweep. -/
def dropDeadWireStep (startRows : Rows p) (useRows : Array (Array ℕ))
    (acc : InlineState p × Array (Option ℕ) × Array Bool × Bool) (idx : ℕ) :
    InlineState p × Array (Option ℕ) × Array Bool × Bool :=
  let (st, origToCur, rowTaken, changed) := acc
  let v := startRows.numWires - 1 - idx
  if v ≤ startRows.numInputs then (st, origToCur, rowTaken, changed)
  else
    let rs := useRows[v]?.getD #[]
    if rs.size != 1 then (st, origToCur, rowTaken, changed)
    else
      match rs[0]? with
      | none => (st, origToCur, rowTaken, changed)
      | some d0 =>
        if rowTaken[d0]?.getD true then (st, origToCur, rowTaken, changed)
        else
          match origToCur[d0]?.join with
          | none => (st, origToCur, rowTaken, changed)
          | some dCur =>
            let (st, okFree) := stepDeadFreeRow st dCur v
            if okFree then
              let rowTaken := rowTaken.setIfInBounds d0 true
              let origToCur := mapLoop origToCur fun opt ↦
                match opt with
                | none => none
                | some r => if r == dCur then none else if r < dCur then some r else some (r - 1)
              (st, origToCur, rowTaken, true)
            else
              let (st, okZero) := stepDeadZeroFactor st dCur v
              if okZero then
                let rowTaken := rowTaken.setIfInBounds d0 true
                let origToCur := mapLoop origToCur fun opt ↦
                  match opt with
                  | none => none
                  | some r => if r == dCur then none else if r < dCur then some r else some (r - 1)
                (st, origToCur, rowTaken, true)
              else
                match startRows.rows[d0]? with
                | none => (st, origToCur, rowTaken, changed)
                | some q1 =>
                  match Opt.canonical q1.C with
                  | [(w0, _), (o, _)] =>
                    if w0 == 0 && startRows.numInputs < o && o < startRows.numWires && o != v then
                      let oRows := useRows[o]?.getD #[]
                      let r20? : Option ℕ :=
                        if oRows.size == 2 then
                          match oRows[0]?, oRows[1]? with
                          | some a, some b =>
                            if a == d0 then some b else if b == d0 then some a else none
                          | _, _ => none
                        else none
                      match r20? with
                      | none => (st, origToCur, rowTaken, changed)
                      | some r20 =>
                        if rowTaken[r20]?.getD true then (st, origToCur, rowTaken, changed)
                        else
                          match origToCur[r20]?.join with
                          | none => (st, origToCur, rowTaken, changed)
                          | some r2Cur =>
                            let (st, okIz) := stepDeadIsZero st dCur r2Cur v o
                            if !okIz then (st, origToCur, rowTaken, changed)
                            else
                              let rowTaken :=
                                (rowTaken.setIfInBounds d0 true).setIfInBounds r20 true
                              let origToCur := mapLoop origToCur fun opt ↦
                                match opt with
                                | none => none
                                | some r =>
                                  if r == dCur || r == r2Cur then none
                                  else
                                    let s1 := if r > dCur then 1 else 0
                                    let s2 := if r > r2Cur then 1 else 0
                                    some (r - s1 - s2)
                              (st, origToCur, rowTaken, true)
                    else (st, origToCur, rowTaken, changed)
                  | _ => (st, origToCur, rowTaken, changed)

/-- Check whether `idx` proves `E` or `-E` strictly positive. -/
private def hasGlobalNonzero (idx : IntervalIndex p) (E : Coefficients p) : Bool :=
  match idx.evalLinearBound E with
  | some ((lo, _), _) => 0 < lo
  | none =>
    match idx.evalLinearBound (Opt.negated E) with
    | some ((lo, _), _) => 0 < lo
    | none => false

/-- Try dropping one single-use nonzero-inverse row pre-filtered by `idx0`. -/
def dropDeadNonzeroInvStep (useRows : Array (Array ℕ)) (idx0 : IntervalIndex p)
    (acc : InlineState p × Bool) (idx : ℕ) : InlineState p × Bool :=
  let (st, dropped) := acc
  if dropped then (st, true)
  else
    let cur := st.1.1
    let v := cur.numWires - 1 - idx
    if v ≤ cur.numInputs then (st, false)
    else
      let rs := useRows[v]?.getD #[]
      if rs.size != 1 then (st, false)
      else
        match rs[0]? with
        | none => (st, false)
        | some d =>
          match cur.rows[d]? with
          | none => (st, false)
          | some qd =>
            if (Opt.canonical qd.C).any (·.1 == v) then (st, false)
            else
              match extractSingleWireFactor? v (Opt.canonical qd.A) (Opt.canonical qd.B) with
              | none => (st, false)
              | some (_, E) =>
                if E.any (·.1 == v) || !hasGlobalNonzero idx0 E then (st, false)
                else
                  let ex := (Array.replicate cur.rows.size false).setIfInBounds d true
                  let iIdx := discoverIntervals cur ex
                  let cert? :=
                    match iIdx.evalLinearBound E with
                    | some ((lo, _), cert) => if 0 < lo then some cert else none
                    | none =>
                      match iIdx.evalLinearBound (Opt.negated E) with
                      | some ((lo, _), cert) => if 0 < lo then some cert else none
                      | none => none
                  match cert? with
                  | none => (st, false)
                  | some cert => stepDeadNonzeroInv st d v cert

/-- Try dropping one dead redundant `num2bits` gate pre-filtered by `idx0`. -/
def dropDeadNum2bitsStep (useRows : Array (Array ℕ)) (idx0 : IntervalIndex p)
    (acc : InlineState p × Bool) (disc : DiscoveredDecomp p) (_ : ℕ) : InlineState p × Bool :=
  let (st, dropped) := acc
  if dropped then (st, true)
  else
    let cur := st.1.1
    match disc.bitSlots? with
    | none => (st, false)
    | some slots =>
      let exprC := Opt.canonical disc.decomp.expr
      if !(2 ^ disc.decomp.width ≤ p &&
          checkBitSlots cur.numInputs cur.numWires disc.decomp.width exprC [] slots.toList) then
        (st, false)
      else
        match buildExcludedMask cur.rows.size disc.droppedRows with
        | none => (st, false)
        | some excluded =>
          let allLocal := slots.toList.all fun (w, _) ↦
            let rs := useRows[w]?.getD #[]
            foldIdx rs true fun ok r _ ↦ ok && excluded[r]?.getD false
          if !allLocal then (st, false)
          else
            let okGlobal :=
              match idx0.evalLinearBound exprC with
              | some ((_, hi), _) => hi < 2 ^ disc.decomp.width
              | none => false
            if !okGlobal then (st, false)
            else
              let iIdx := discoverIntervals cur excluded
              match iIdx.evalLinearBound exprC with
              | some ((_, hi), cert) =>
                if hi < 2 ^ disc.decomp.width then
                  stepDeadNum2bits st disc.droppedRows slots disc.decomp disc.elimIdx? cert
                else (st, false)
              | none => (st, false)

/-- Drop one interval-justified dead nonzero inverse or redundant `num2bits` gate. -/
def dropDeadIntervalSweep (st : InlineState p) : InlineState p × Bool :=
  let cur := st.1.1
  let (useRows, _) := buildWireStats cur
  let idx0 := discoverIntervals cur (Array.replicate cur.rows.size false)
  let nAux := cur.numWires - (cur.numInputs + 1)
  let (st, invChanged) := foldRange 0 nAux (st, false) (dropDeadNonzeroInvStep useRows idx0)
  if invChanged then (st, true)
  else foldIdx idx0.decomps (st, false) (dropDeadNum2bitsStep useRows idx0)

/-- Drop dead affine rows, zero-factor rows, `isZero` pairs, nonzero inverses and redundant `num2bits` gates in cascade. -/
def dropDeadUnits (st : InlineState p) : InlineState p × Bool :=
  go (st.1.1.rows.size + 1) st false
where
  go : ℕ → InlineState p → Bool → InlineState p × Bool
    | 0, st, anyChanged => (st, anyChanged)
    | fuel + 1, st, anyChanged =>
      let startRows := st.1.1
      let m := startRows.rows.size
      let (useRows, _) := buildWireStats startRows
      let origToCur : Array (Option ℕ) := Array.ofFn fun i : Fin m ↦ some i.val
      let rowTaken : Array Bool := Array.replicate m false
      let nAux := startRows.numWires - (startRows.numInputs + 1)
      let (st, _, _, sweepChanged) :=
        foldRange 0 nAux (st, origToCur, rowTaken, false) (dropDeadWireStep startRows useRows)
      if sweepChanged then go fuel st true
      else
        let (st, intChanged) := dropDeadIntervalSweep st
        if intChanged then go fuel st true else (st, anyChanged)

/-- Run one full round of implied-zero, boolean, interval, wire-inlining and dead-unit steps. -/
def runRound (st : InlineState p) : InlineState p × Bool :=
  let (st, c0) := simplifyImpliedZeroRows st
  let (useRows, mulUses) := buildWireStats st.1.1
  let idx := discoverFacts st.1.1 useRows
  let (st, c1) := simplifyBoolRows st idx
  let (st, ci) := simplifyIntervalRows st
  let (useRows, mulUses) := if c1 || ci then buildWireStats st.1.1 else (useRows, mulUses)
  let idx := if c1 || ci then discoverFacts st.1.1 useRows else idx
  let (st, c2) := inlineWiresRound st idx useRows mulUses
  let (useRows, mulUses) := if c2 then buildWireStats st.1.1 else (useRows, mulUses)
  let (st, cd) := distributiveInlineRound st useRows mulUses
  let (st, c3) := dropDeadUnits st
  (st, c0 || c1 || ci || c2 || cd || c3)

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
