import Clap.Model.ConstraintSystem.toCs
import Clap.Compiler.Loops
import Clap.Compiler.Opt.Poly4

/-!
# Pre-lowering boolean reduction and inlining

Rewrites constraint system assertions using strictly earlier boolean and defining assertions.
-/

namespace Clap.Opt.Inline

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Collect reachable nodes of `root` in `σ` in bottom-up post-order. -/
def collectTopo (σ : HashConsSt p) (root : ExprRef) : Array ExprRef :=
  go σ [(false, root)] {} #[] (2 * σ.size + 2)
where
  go (σ : HashConsSt p) (stack : List (Bool × ExprRef)) (visited : Std.HashSet ExprRef)
      (out : Array ExprRef) : ℕ → Array ExprRef
    | 0 => out
    | fuel + 1 =>
      match stack with
      | [] => out
      | (true, r) :: rest => go σ rest visited (out.push r) fuel
      | (false, r) :: rest =>
        if visited.contains r || r ≥ σ.size then go σ rest visited out fuel
        else
          let visited := visited.insert r
          match σ.exprs[r]? with
          | some (.binary_op l r' _) =>
            go σ ((false, l) :: (false, r') :: (true, r) :: rest) visited out fuel
          | some _ => go σ rest visited (out.push r) fuel
          | none => go σ rest visited out fuel

/-- Compute the `Poly4` of node `r` from `σ`, boolean flags, definitions and `memo`. -/
def stepPoly4 (σ : HashConsSt p) (isBool : ℕ → Bool) (defs : Std.HashMap ℕ (Poly4 p))
    (useDefs : Bool) (memo : Std.HashMap ExprRef (Poly4 p)) (r : ExprRef) :
    Std.HashMap ExprRef (Poly4 p) :=
  match σ.exprs[r]? with
  | some (.c k) => memo.insert r (Poly4.const k)
  | some (.v s) =>
    let f := if useDefs then (defs[s + 1]?).getD (Poly4.var (s + 1)) else Poly4.var (s + 1)
    memo.insert r f
  | some (.binary_op l r' op) =>
    match memo[l]?, memo[r']? with
    | some fL, some fR =>
      match op with
      | .add =>
        let f := Poly4.add fL fR
        if f.length ≤ maxPoly4Terms then memo.insert r f else memo
      | .sub =>
        let f := Poly4.sub fL fR
        if f.length ≤ maxPoly4Terms then memo.insert r f else memo
      | .mul =>
        match Poly4.mul? fL fR with
        | some f => memo.insert r (Poly4.reduceBool isBool f)
        | none => memo
    | _, _ => memo
  | none => memo

/-- Evaluate `topo` into a `Poly4` memo table. -/
def evalTopoPoly4 (σ : HashConsSt p) (isBool : ℕ → Bool) (defs : Std.HashMap ℕ (Poly4 p))
    (useDefs : Bool) (topo : Array ExprRef) : Std.HashMap ExprRef (Poly4 p) :=
  foldIdx topo {} fun memo r _ ↦ stepPoly4 σ isBool defs useDefs memo r

/-- Wire indices at least one appearing in `q`. -/
def wiresGe1 (q : NormalQuadratic p) : List ℕ :=
  (q.A ++ q.B ++ q.C).filterMap fun (i, _) ↦ if i == 0 then none else some i

/-- Factor `f` into a validated row using only variables already present in `f`. -/
def rowForPoly? (f : Poly4 p) : Option (NormalQuadratic p) :=
  let fVars := Poly4.vars f
  match Poly4.toRow? (Poly4.maxVar f + 1) f with
  | some q =>
    if (wiresGe1 q).all (fun w ↦ fVars.contains w) then some q else none
  | none => none

/-- Build heap nodes for a single linear term `(i, c)`. -/
def materializeTerm (t : ℕ × ZMod p) : HashConsM p ExprRef :=
  let (i, c) := t
  if i == 0 then HashConsM.mkConstant c
  else if c.val == 1 then HashConsM.mkVar (i - 1)
  else do
    let kc ← HashConsM.mkConstant c
    let v ← HashConsM.mkVar (i - 1)
    HashConsM.mkMul kc v

/-- Accumulate heap nodes for remaining terms of a linear combination. -/
def materializeCoeffsAux (acc : ExprRef) : Coefficients p → HashConsM p ExprRef
  | [] => pure acc
  | t :: rest => do
    let term ← materializeTerm t
    let sum ← HashConsM.mkAdd acc term
    materializeCoeffsAux sum rest

/-- Build heap nodes for a linear combination `a`. -/
def materializeCoeffs : Coefficients p → HashConsM p ExprRef
  | [] => HashConsM.mkConstant 0
  | t :: rest => do
    let init ← materializeTerm t
    materializeCoeffsAux init rest

/-- Build rank-one heap nodes for `q`. -/
def materializeRow (q : NormalQuadratic p) : HashConsM p ExprRef :=
  if q.B == [(0, 1)] && q.C.isEmpty then
    materializeCoeffs q.A
  else if q.C.isEmpty then do
    let a ← materializeCoeffs q.A
    let b ← materializeCoeffs q.B
    HashConsM.mkMul a b
  else do
    let a ← materializeCoeffs q.A
    let b ← materializeCoeffs q.B
    let prod ← HashConsM.mkMul a b
    let c ← materializeCoeffs q.C
    HashConsM.mkSub prod c

/-- Run `m` on `heap` and record `origRef` as the origin of every appended node. -/
def runWithOrigin (origRef : ExprRef) (m : HashConsM p ExprRef) (heap : HashConsSt p)
    (origins : Array ExprRef) : ExprRef × HashConsSt p × Array ExprRef :=
  let oldSize := heap.size
  let (ref, heap') := m.run heap
  let origins' := foldRange oldSize heap'.size origins fun out _ ↦ out.push origRef
  (ref, heap', origins')

/-- Lightweight rank classification of a heap expression. -/
inductive AstRank where
  | const
  | affine
  | quad
  | nonRank1
  deriving BEq

/-- Combine two child ranks under binary operator `op`. -/
def combineRank (op : BinaryOp) (l r : ExprRef) (rl rr : AstRank) : AstRank :=
  match op with
  | .add =>
    match rl, rr with
    | .const, .const => .const
    | .const, .affine | .affine, .const | .affine, .affine => .affine
    | .quad, .const | .quad, .affine | .const, .quad | .affine, .quad => .quad
    | .quad, .quad => if l == r then .quad else .nonRank1
    | _, _ => .nonRank1
  | .sub =>
    match rl, rr with
    | .const, .const => .const
    | .const, .affine | .affine, .const | .affine, .affine => .affine
    | .quad, .const | .quad, .affine | .const, .quad | .affine, .quad => .quad
    | .quad, .quad => if l == r then .const else .nonRank1
    | _, _ => .nonRank1
  | .mul =>
    match rl, rr with
    | .const, x | x, .const => x
    | .affine, .affine => .quad
    | _, _ => .nonRank1

/-- Rank classification of a materialized row `q`. -/
def rankOfRow (q : NormalQuadratic p) : AstRank :=
  if q.B == [(0, 1)] && q.C.isEmpty then
    if (Opt.constantOf? q.A).isSome then .const else .affine
  else .quad

/-- Check whether `root` is already rank one and whether it mentions any boolean wire. -/
private def checkAstRank (σ : HashConsSt p) (isBool : ℕ → Bool) (topo : Array ExprRef)
    (root : ExprRef) : AstRank × Bool :=
  let (ranks, hasBool) :=
    foldIdx topo (({} : Std.HashMap ExprRef AstRank), false) fun (ranks, hasBool) r _ ↦
      match σ.exprs[r]? with
      | some (.c _) => (ranks.insert r .const, hasBool)
      | some (.v s) => (ranks.insert r .affine, hasBool || isBool (s + 1))
      | some (.binary_op l r' op) =>
        let rl := (ranks[l]?).getD .nonRank1
        let rr := (ranks[r']?).getD .nonRank1
        (ranks.insert r (combineRank op l r' rl rr), hasBool)
      | none => (ranks, hasBool)
  ((ranks[root]?).getD .nonRank1, hasBool)

/-- Whether `f` is a constant or a single unit variable. -/
private def isSimplePoly (f : Poly4 p) : Bool :=
  match f with
  | [] => true
  | [([], _)] => true
  | [([_], c)] => c.val == 1
  | _ => false

/-- Validated bit constraint `k * (b - b^2) = 0` check. -/
def isBitConstraint (f : Poly4 p) (b : ℕ) (k : ZMod p) : Bool :=
  b > 0 && k.val != 0 &&
  (Poly4.sub f (Poly4.scale k
    (Poly4.sub (Poly4.var b) (Poly4.mulRaw (Poly4.var b) (Poly4.var b))))).isEmpty

/-- Extract a boolean wire from a bit constraint polynomial. -/
def bitWireOf? (f : Poly4 p) : Option ℕ :=
  match f with
  | [([b], k), _] => if isBitConstraint f b k then some b else none
  | _ => none

/-- Validated `isZero` pair check on two polynomials. -/
def isValidIsZeroPair (f₁ f₂ A E : Poly4 p) (o : ℕ) (k₁ k₂ : ZMod p) : Bool :=
  o > 0 && k₁.val != 0 && k₂.val != 0 &&
  (Poly4.sub f₁ (Poly4.add (Poly4.mulRaw A E)
    (Poly4.scale k₁ (Poly4.sub (Poly4.const 1) (Poly4.var o))))).isEmpty &&
  (Poly4.sub f₂ (Poly4.scale k₂ (Poly4.mulRaw (Poly4.var o) E))).isEmpty

/-- Solve linear `A` such that `A * E = rem` for linear `E` and quadratic `rem`. -/
def solveQuotientLinear? (rem E : Poly4 p) : Option (Poly4 p) :=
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

/-- Candidate `isZero` flag wires from a product polynomial `f₂`. -/
private def isZeroFlagCands (f₂ : Poly4 p) : List ℕ :=
  match f₂.find? (fun (m, _) ↦ m.length == 2) with
  | some ([u, v], _) => if u == v then [u] else [u, v]
  | _ => []

/-- Extract a validated `isZero` flag witness `(o, A, E, k₁, k₂)` from `(f₁, f₂)`. -/
def matchIsZeroPair? (f₁ f₂ : Poly4 p) : Option (ℕ × Poly4 p × Poly4 p × ZMod p × ZMod p) :=
  (isZeroFlagCands f₂).findSome? fun o ↦
    if o == 0 || !f₂.all (fun (m, _) ↦ m.contains o) then none
    else
      let E := Poly4.canonical (f₂.map fun (m, c) ↦ (m.erase o, c))
      let k₁ := -(Poly4.coeffOf [o] f₁)
      if k₁.val == 0 then none
      else
        let rem := Poly4.sub f₁ (Poly4.scale k₁ (Poly4.sub (Poly4.const 1) (Poly4.var o)))
        match solveQuotientLinear? rem E with
        | some A =>
          if isValidIsZeroPair f₁ f₂ A E o k₁ 1 then some (o, A, E, k₁, 1) else none
        | none => none

/-- Validated wire definition `k * (y - P) = 0` check. -/
def isWireDef (f P : Poly4 p) (y : ℕ) (k : ZMod p) : Bool :=
  y > 0 && k.val != 0 && !Poly4.mentionsVar y P &&
  (Poly4.sub f (Poly4.scale k (Poly4.sub (Poly4.var y) P))).isEmpty

/-- Extract the largest linear-only wire definition `(y, P)` of degree at most two from `f`. -/
def extractDef? (f : Poly4 p) : Option (ℕ × Poly4 p) :=
  if Poly4.maxDeg f > 2 || f.length > 17 then none
  else
    let nonLin := f.flatMap fun (m, _) ↦ if m.length ≥ 2 then m else []
    let linOnly := f.filterMap fun (m, c) ↦
      match m with
      | [y] => if y > 0 && c.val != 0 && !nonLin.contains y then some y else none
      | _ => none
    match linOnly.foldl max 0 with
    | 0 => none
    | y =>
      let k := Poly4.coeffOf [y] f
      if k.val == 0 then none
      else
        let invNegK := -(Opt.inv k)
        let rest := Poly4.sub f (Poly4.scale k (Poly4.var y))
        let P := Poly4.scale invNegK rest
        if P.length ≤ 16 && Poly4.maxDeg P ≤ 2 && isWireDef f P y k then some (y, P) else none

/-- Mark wire `b` boolean in `bools`, growing the array when needed. -/
def markBool (bools : Array Bool) (b : ℕ) : Array Bool :=
  if b < bools.size then bools.set! b true
  else
    let grown := foldRange bools.size (b + 1) bools fun arr _ ↦ arr.push false
    grown.set! b true

/-- Rewrite assertion `root` on `heap` using strictly earlier facts. -/
def rewriteAssertion (σ : HashConsSt p) (isBool : ℕ → Bool) (defs : Std.HashMap ℕ (Poly4 p))
    (topo : Array ExprRef) (memoPlain : Std.HashMap ExprRef (Poly4 p))
    (root : ExprRef) (heap : HashConsSt p) (origins : Array ExprRef) :
    ExprRef × HashConsSt p × Array ExprRef :=
  let (rootRank, hasBool) := checkAstRank σ isBool topo root
  if rootRank != .nonRank1 then
    if !hasBool then (root, heap, origins)
    else
      match memoPlain[root]? with
      | some f =>
        if isSimplePoly f then
          match rowForPoly? f with
          | some q => runWithOrigin root (materializeRow q) heap origins
          | none => (root, heap, origins)
        else (root, heap, origins)
      | none => (root, heap, origins)
  else
    let memoDefs := if defs.isEmpty then {} else evalTopoPoly4 σ isBool defs true topo
    let (rewritten, ranks, heap', origins') :=
      foldIdx topo (({} : Std.HashMap ExprRef ExprRef), ({} : Std.HashMap ExprRef AstRank),
          heap, origins) fun (rewritten, ranks, heap, origins) r _ ↦
        match σ.exprs[r]? with
        | some (.c _) => (rewritten, ranks.insert r .const, heap, origins)
        | some (.v _) => (rewritten, ranks.insert r .affine, heap, origins)
        | some (.binary_op l r' op) =>
          let l' := (rewritten[l]?).getD l
          let r'' := (rewritten[r']?).getD r'
          let rl := (ranks[l]?).getD .nonRank1
          let rr := (ranks[r']?).getD .nonRank1
          let curRank := combineRank op l' r'' rl rr
          let tryMat (f? : Option (Poly4 p)) (allowQuadCollapse : Bool) :
              Option (NormalQuadratic p) :=
            match f? with
            | some f =>
              if curRank == .nonRank1 || (allowQuadCollapse && curRank == .quad && Poly4.maxDeg f ≤ 1) then
                rowForPoly? f
              else none
            | none => none
          let mat? :=
            match tryMat memoPlain[r]? true with
            | some q => some q
            | none => if curRank == .nonRank1 then tryMat memoDefs[r]? false else none
          match mat? with
          | some q =>
            let (ref, heap, origins) := runWithOrigin r (materializeRow q) heap origins
            (rewritten.insert r ref, ranks.insert r (rankOfRow q), heap, origins)
          | none =>
            if l' != l || r'' != r' then
              let (ref, heap, origins) :=
                runWithOrigin r (HashConsM.saveExpr (.binary_op l' r'' op)) heap origins
              (rewritten.insert r ref, ranks.insert r curRank, heap, origins)
            else
              (rewritten, ranks.insert r curRank, heap, origins)
        | none => (rewritten, ranks, heap, origins)
    if (ranks[root]?).getD .nonRank1 == .nonRank1 then (root, heap, origins)
    else ((rewritten[root]?).getD root, heap', origins')

/-- State threaded across assertions during `runCs`. -/
structure CsState (p : ℕ) where
  eq0s : Array ExprRef
  heap : HashConsSt p
  origins : Array ExprRef
  bools : Array Bool
  defs : Std.HashMap ℕ (Poly4 p)
  prevPoly : Option (Poly4 p)

/-- Process one assertion `root`, updating `st` with rewritten ref and newly justified facts. -/
def stepAssertion (σ : HashConsSt p) (st : CsState p) (root : ExprRef) : CsState p :=
  let ⟨eq0s, heap, origins, bools, defs, prevPoly⟩ := st
  let isBool (b : ℕ) : Bool := bools[b]?.getD false
  let topo := collectTopo σ root
  let memoPlain := evalTopoPoly4 σ isBool {} false topo
  let (root', heap, origins) := rewriteAssertion σ isBool defs topo memoPlain root heap origins
  let eq0s := eq0s.push root'
  let (bools, defs, prevPoly) :=
    match memoPlain[root]? with
    | none => (bools, defs, none)
    | some f =>
      let bools := match bitWireOf? f with
        | some b => markBool bools b
        | none => bools
      let bools := match prevPoly with
        | some fPrev =>
          match matchIsZeroPair? fPrev f with
          | some (o, _, _, _, _) => markBool bools o
          | none => bools
        | none => bools
      let isBool' (b : ℕ) : Bool := bools[b]?.getD false
      let (bools, defs) := match extractDef? f with
        | some (y, P) =>
          let bools :=
            if (Poly4.reduceBool isBool' (Poly4.sub (Poly4.mulRaw P P) P)).isEmpty then
              markBool bools y
            else bools
          let defs := if defs.contains y then defs else defs.insert y P
          (bools, defs)
        | none => (bools, defs)
      (bools, defs, some f)
  ⟨eq0s, heap, origins, bools, defs, prevPoly⟩

/-- Rewrite `cs` using boolean idempotence and earlier definitions, returning the node origin map. -/
def runCs (cs : ConstraintSystem p) : ConstraintSystem p × (ExprRef → ExprRef) :=
  let initSize := cs.σ.size
  if foldIdx cs.eq0s true fun inside r _ ↦ inside && r < initSize then
    let init : CsState p :=
      ⟨.emptyWithCapacity cs.eq0s.size, cs.σ, #[], #[], {}, none⟩
    let st := foldIdx cs.eq0s init fun st root _ ↦ stepAssertion cs.σ st root
    (⟨st.eq0s, st.heap⟩, fun r ↦ if r < initSize then r else st.origins[r - initSize]?.getD r)
  else (cs, fun r ↦ r)

end Clap.Opt.Inline
