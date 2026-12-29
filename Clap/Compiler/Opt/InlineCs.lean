import Clap.Model.ConstraintSystem.toCs
import Clap.Compiler.Loops
import Clap.Compiler.Opt.Poly4

/-!
# Pre-lowering boolean and mutual-exclusion reduction

Rewrites constraint system assertions using strictly earlier boolean, exclusion and defining facts.
-/

namespace Clap.Opt.Inline

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Collect reachable nodes of `root` in `σ` in bottom-up post-order. -/
def collectTopo (σ : HashConsSt p) (root : ExprRef) : Array ExprRef :=
  go σ [(false, root)] {} #[] (4 * σ.size + 2)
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

/-- Compute the `Poly4` of node `r` from `σ`, facts, definitions and `memo`. -/
def stepPoly4 (σ : HashConsSt p) (isBool : ℕ → Bool) (isExcl : ℕ → ℕ → Bool)
    (defs : Std.HashMap ℕ (Poly4 p)) (useDefs : Bool)
    (memo : Std.HashMap ExprRef (Poly4 p)) (r : ExprRef) :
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
        | some f => memo.insert r (Poly4.reduceEnv isBool isExcl f)
        | none => memo
    | _, _ => memo
  | none => memo

/-- Evaluate `topo` into a `Poly4` memo table. -/
def evalTopoPoly4 (σ : HashConsSt p) (isBool : ℕ → Bool) (isExcl : ℕ → ℕ → Bool)
    (defs : Std.HashMap ℕ (Poly4 p)) (useDefs : Bool) (topo : Array ExprRef) :
    Std.HashMap ExprRef (Poly4 p) :=
  foldIdx topo {} fun memo r _ ↦ stepPoly4 σ isBool isExcl defs useDefs memo r

/-- Maximum linear term count per component of an unexpanded bilinear form. -/
def maxBilinTerms : ℕ := 512

/-- Unexpanded affine or rank-one bilinear form over canonical linear combinations. -/
inductive BilinForm (p : ℕ) where
  | lin (L : Coefficients p)
  | quad (A B L : Coefficients p)

namespace BilinForm

/-- Negate a bilinear form. -/
def neg (bf : BilinForm p) : BilinForm p :=
  match bf with
  | .lin L => .lin (Opt.negated L)
  | .quad A B L => .quad (Opt.negated A) B (Opt.negated L)

/-- Scale a bilinear form by a field constant. -/
def scale (k : ZMod p) (bf : BilinForm p) : BilinForm p :=
  if k.val == 0 then .lin []
  else
    match bf with
    | .lin L => .lin (Opt.scaled k L)
    | .quad A B L => .quad (Opt.scaled k A) B (Opt.scaled k L)

/-- Add two bilinear forms, merging quadratic terms that share a monic factor. -/
def add? (x y : BilinForm p) : Option (BilinForm p) :=
  match x, y with
  | .lin L₁, .lin L₂ =>
    let L := Opt.canonical (L₁ ++ L₂)
    if L.length ≤ maxBilinTerms then some (.lin L) else none
  | .quad A B L₁, .lin L₂ =>
    let L := Opt.canonical (L₁ ++ L₂)
    if L.length ≤ maxBilinTerms then some (.quad A B L) else none
  | .lin L₁, .quad A B L₂ =>
    let L := Opt.canonical (L₁ ++ L₂)
    if L.length ≤ maxBilinTerms then some (.quad A B L) else none
  | .quad A₁ B₁ L₁, .quad A₂ B₂ L₂ =>
    let (Am₁, uA₁) := Opt.monic A₁
    let (Bm₁, uB₁) := Opt.monic B₁
    let (Am₂, uA₂) := Opt.monic A₂
    let (Bm₂, uB₂) := Opt.monic B₂
    if !(uA₁.val != 0 && uB₁.val != 0 && uA₂.val != 0 && uB₂.val != 0) then none
    else
      let kAm₁ := Opt.key Am₁
      let kBm₁ := Opt.key Bm₁
      let kAm₂ := Opt.key Am₂
      let kBm₂ := Opt.key Bm₂
      let fg? : Option (Coefficients p × Coefficients p) :=
        if kAm₁ == kAm₂ then
          some (Am₁, Opt.canonical (Opt.scaled (Opt.inv uA₁) B₁ ++ Opt.scaled (Opt.inv uA₂) B₂))
        else if kAm₁ == kBm₂ then
          some (Am₁, Opt.canonical (Opt.scaled (Opt.inv uA₁) B₁ ++ Opt.scaled (Opt.inv uB₂) A₂))
        else if kBm₁ == kAm₂ then
          some (Bm₁, Opt.canonical (Opt.scaled (Opt.inv uB₁) A₁ ++ Opt.scaled (Opt.inv uA₂) B₂))
        else if kBm₁ == kBm₂ then
          some (Bm₁, Opt.canonical (Opt.scaled (Opt.inv uB₁) A₁ ++ Opt.scaled (Opt.inv uB₂) A₂))
        else none
      match fg? with
      | none => none
      | some (F, G) =>
        let L := Opt.canonical (L₁ ++ L₂)
        if F.length ≤ maxBilinTerms && G.length ≤ maxBilinTerms && L.length ≤ maxBilinTerms then
          if G.isEmpty then some (.lin L) else some (.quad F G L)
        else none

/-- Subtract two bilinear forms. -/
def sub? (x y : BilinForm p) : Option (BilinForm p) :=
  add? x (neg y)

/-- Multiply two bilinear forms when the result stays rank-one. -/
def mul? (x y : BilinForm p) : Option (BilinForm p) :=
  match x, y with
  | .lin L₁, _ =>
    match Opt.constantOf? L₁ with
    | some k => some (scale k y)
    | none =>
      match y with
      | .lin L₂ =>
        match Opt.constantOf? L₂ with
        | some k => some (scale k (.lin L₁))
        | none =>
          let _ : Mul (ZMod p) := inferInstance
          let (a₀, Ah) := Opt.splitConst L₁
          let (b₀, Bh) := Opt.splitConst L₂
          let c := a₀ * b₀
          let L := Opt.canonical
            (Opt.scaled a₀ Bh ++ Opt.scaled b₀ Ah ++ (if c.val == 0 then [] else [(0, c)]))
          if L.length > maxBilinTerms then none
          else if Ah.isEmpty || Bh.isEmpty then some (.lin L)
          else some (.quad Ah Bh L)
      | .quad _ _ _ => none
  | .quad _ _ _, .lin L₂ =>
    match Opt.constantOf? L₂ with
    | some k => some (scale k x)
    | none => none
  | .quad _ _ _, .quad _ _ _ => none

/-- Convert a bilinear form to a rank-one quadratic row. -/
def toRow (bf : BilinForm p) : NormalQuadratic p :=
  match bf with
  | .lin L => ⟨L, [(0, 1)], []⟩
  | .quad A B L => ⟨A, B, Opt.negated L⟩

end BilinForm

/-- Compute the `BilinForm` of node `r` from `σ` and `memo`. -/
def stepBilin (σ : HashConsSt p) (memo : Std.HashMap ExprRef (BilinForm p)) (r : ExprRef) :
    Std.HashMap ExprRef (BilinForm p) :=
  match σ.exprs[r]? with
  | some (.c k) => memo.insert r (.lin (if k.val == 0 then [] else [(0, k)]))
  | some (.v s) => memo.insert r (.lin [(s + 1, 1)])
  | some (.binary_op l r' op) =>
    match memo[l]?, memo[r']? with
    | some bfL, some bfR =>
      let res? := match op with
        | .add => BilinForm.add? bfL bfR
        | .sub => BilinForm.sub? bfL bfR
        | .mul => BilinForm.mul? bfL bfR
      match res? with
      | some bf => memo.insert r bf
      | none => memo
    | _, _ => memo
  | none => memo

/-- Evaluate `topo` into a `BilinForm` memo table. -/
def evalTopoBilin (σ : HashConsSt p) (topo : Array ExprRef) :
    Std.HashMap ExprRef (BilinForm p) :=
  foldIdx topo {} fun memo r _ ↦ stepBilin σ memo r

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

/-- Check the rank of `root` and whether `topo` mentions known facts or definitions. -/
private def checkAstRank (σ : HashConsSt p) (isBool : ℕ → Bool) (isExcl : ℕ → ℕ → Bool)
    (defs : Std.HashMap ℕ (Poly4 p)) (topo : Array ExprRef) (root : ExprRef) :
    AstRank × Bool × Bool :=
  let (ranks, hasFact, hasDef, _) :=
    foldIdx topo (({} : Std.HashMap ExprRef AstRank), false, false, ([] : List ℕ))
      fun (ranks, hasFact, hasDef, seen) r _ ↦
        match σ.exprs[r]? with
        | some (.c _) => (ranks.insert r .const, hasFact, hasDef, seen)
        | some (.v s) =>
          let w := s + 1
          let hasDef := hasDef || (!defs.isEmpty && defs.contains w)
          if hasFact then
            (ranks.insert r .affine, true, hasDef, seen)
          else if seen.contains w then
            (ranks.insert r .affine, false, hasDef, seen)
          else if isBool w || seen.any (isExcl w) then
            (ranks.insert r .affine, true, hasDef, seen)
          else
            let seen := if seen.length < 64 then w :: seen else seen
            (ranks.insert r .affine, false, hasDef, seen)
        | some (.binary_op l r' op) =>
          let rl := (ranks[l]?).getD .nonRank1
          let rr := (ranks[r']?).getD .nonRank1
          (ranks.insert r (combineRank op l r' rl rr), hasFact, hasDef, seen)
        | none => (ranks, hasFact, hasDef, seen)
  ((ranks[root]?).getD .nonRank1, hasFact, hasDef)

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

/-- Validated direct zero-product `k * (u * v) = 0` check. -/
def isZeroProd (f : Poly4 p) (u v : ℕ) (k : ZMod p) : Bool :=
  u > 0 && v > 0 && u != v && k.val != 0 &&
  (Poly4.sub f (Poly4.scale k (Poly4.mulRaw (Poly4.var u) (Poly4.var v)))).isEmpty

/-- Extract a validated direct zero-product `(u, v, k)` from `f`. -/
def zeroProdOf? (f : Poly4 p) : Option (ℕ × ℕ × ZMod p) :=
  match f with
  | [([u, v], k)] => if isZeroProd f u v k then some (u, v, k) else none
  | _ => none

/-- Validated offset zero-product `k * (o * (E + δ)) = 0` check. -/
def isOffsetFactor (f E : Poly4 p) (o : ℕ) (δ k : ZMod p) : Bool :=
  o > 0 && k.val != 0 && !E.isEmpty && (Poly4.coeffOf [] E).val == 0 &&
  (Poly4.sub f (Poly4.scale k (Poly4.mulRaw (Poly4.var o) (Poly4.add E (Poly4.const δ))))).isEmpty

/-- Extract all validated normalized offset zero-product factorizations `(o, E, δ, k)` from `f`. -/
def offsetFactorsOf (f : Poly4 p) : List (ℕ × Poly4 p × ZMod p × ZMod p) :=
  match f with
  | [] => []
  | (m₀, _) :: _ =>
    let _ : Mul (ZMod p) := inferInstance
    let cands := m₀.eraseDups.filter (· > 0)
    cands.filterMap fun o ↦
      if !f.all (fun (m, _) ↦ m.contains o) then none
      else
        let EFull := Poly4.canonical (f.map fun (m, c) ↦ (m.erase o, c))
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
            if isOffsetFactor f ENorm o δ lead then some (o, ENorm, δ, lead) else none

/-- Validated wire definition `k * (y - P) = 0` check. -/
def isWireDef (f P : Poly4 p) (y : ℕ) (k : ZMod p) : Bool :=
  y > 0 && k.val != 0 && !Poly4.mentionsVar y P &&
  (Poly4.sub f (Poly4.scale k (Poly4.sub (Poly4.var y) P))).isEmpty

/-- Extract the largest linear-only wire definition `(y, P)` from `f`. -/
def extractDef? (f : Poly4 p) : Option (ℕ × Poly4 p) :=
  let d := Poly4.maxDeg f
  let cap := if d ≤ 1 then maxPoly4Terms / 2 else 16
  if d > 2 || f.length > cap + 1 then none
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
        if P.length ≤ cap && Poly4.maxDeg P ≤ 2 && isWireDef f P y k then some (y, P) else none

/-- Grow `arr` with `defVal` so `idx` is in bounds. -/
def growArray {α : Type} (arr : Array α) (idx : ℕ) (defVal : α) : Array α :=
  if idx < arr.size then arr
  else foldRange arr.size (idx + 1) arr fun a _ ↦ a.push defVal

/-- Canonical ordered wire pair `(min u v, max u v)`. -/
def normPairCs (u v : ℕ) : ℕ × ℕ :=
  if u ≤ v then (u, v) else (v, u)

/-- Mutual-exclusion index over normalized offset-zero groups and explicit wire pairs. -/
structure CsExcl (p : ℕ) where
  groupIds : Std.HashMap (Poly4 p) ℕ
  groupPolys : Array (Poly4 p)
  groupMembers : Array (List (ℕ × ZMod p))
  wireGroups : Array (List (ℕ × ZMod p))
  pairs : Std.HashSet (ℕ × ℕ)
  adj : Array (List ℕ)

/-- Empty mutual-exclusion index. -/
def CsExcl.empty : CsExcl p :=
  ⟨{}, #[], #[], #[], {}, #[]⟩

/-- Query whether wires `u` and `v` are known mutually exclusive in `ex`. -/
def CsExcl.query (ex : CsExcl p) (u v : ℕ) : Bool :=
  if u == 0 || v == 0 || u == v then false
  else if ex.pairs.contains (normPairCs u v) then true
  else
    let gu := ex.wireGroups[u]?.getD []
    let gv := ex.wireGroups[v]?.getD []
    gu.any fun (gid1, d1) ↦ gv.any fun (gid2, d2) ↦ gid1 == gid2 && d1.val != d2.val

/-- Record an explicit mutually exclusive wire pair `(u, v)` into `ex`. -/
def CsExcl.addPair (ex : CsExcl p) (u v : ℕ) : CsExcl p :=
  let ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩ := ex
  if u == 0 || v == 0 || u == v then
    ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩
  else
    let key := normPairCs u v
    if pairs.contains key then
      ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩
    else
      let pairs := pairs.insert key
      let adj := growArray adj (max u v) []
      let adj := adj.modify u (v :: ·)
      let adj := adj.modify v (u :: ·)
      ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩

/-- Record an offset zero-product membership `(o, E_norm, δ)` into `ex`. -/
def CsExcl.addOffset (ex : CsExcl p) (o : ℕ) (ENorm : Poly4 p) (δ : ZMod p) : CsExcl p :=
  let ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩ := ex
  let existing? :=
    match groupIds[ENorm]? with
    | some gid =>
      match groupPolys[gid]? with
      | some E' => if (Poly4.sub E' ENorm).isEmpty then some gid else none
      | none => none
    | none => none
  let (gid, groupIds, groupPolys, groupMembers) :=
    match existing? with
    | some gid => (gid, groupIds, groupPolys, groupMembers)
    | none =>
      let gid := groupPolys.size
      (gid, groupIds.insert ENorm gid, groupPolys.push ENorm, groupMembers.push [])
  let cur := wireGroups[o]?.getD []
  if cur.any (fun (g, d) ↦ g == gid && d.val == δ.val) then
    ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩
  else
    let wireGroups := growArray wireGroups o []
    let wireGroups := wireGroups.modify o ((gid, δ) :: ·)
    let groupMembers :=
      if (groupMembers[gid]?.getD []).length < 64 then
        groupMembers.modify gid ((o, δ) :: ·)
      else groupMembers
    ⟨groupIds, groupPolys, groupMembers, wireGroups, pairs, adj⟩

/-- Candidate wires to test for derived mutual exclusion against `y = P`. -/
private def derivedExclCands (ex : CsExcl p) (y : ℕ) (P : Poly4 p) : List ℕ :=
  let pVars := Poly4.vars P
  let fromAdj := pVars.flatMap fun u ↦ ex.adj[u]?.getD []
  let fromGroups := pVars.flatMap fun u ↦
    (ex.wireGroups[u]?.getD []).flatMap fun (gid, du) ↦
      (ex.groupMembers[gid]?.getD []).filterMap fun (v, dv) ↦
        if dv.val != du.val then some v else none
  let raw := pVars ++ fromAdj ++ fromGroups
  (raw.filter fun v ↦ v > 0 && v != y).eraseDups

/-- Record validated derived exclusions `(y, v)` for `y = P` into `ex`. -/
def recordDerivedExcls (isBool : ℕ → Bool) (ex : CsExcl p) (y : ℕ) (P : Poly4 p) : CsExcl p :=
  let cands := derivedExclCands ex y P
  let isExcl0 := ex.query
  cands.foldl (init := ex) fun acc v ↦
    if v > 0 && v != y && !acc.query y v &&
        (Poly4.reduceEnv isBool isExcl0 (Poly4.mulRaw P (Poly4.var v))).isEmpty then
      acc.addPair y v
    else acc

/-- Mark wire `b` boolean in `bools`, growing the array when needed. -/
def markBool (bools : Array Bool) (b : ℕ) : Array Bool :=
  if b < bools.size then bools.set! b true
  else
    let grown := foldRange bools.size (b + 1) bools fun arr _ ↦ arr.push false
    grown.set! b true

/-- Rewrite assertion `root` on `heap` using strictly earlier facts. -/
def rewriteAssertion (σ : HashConsSt p) (isBool : ℕ → Bool) (isExcl : ℕ → ℕ → Bool)
    (defs : Std.HashMap ℕ (Poly4 p)) (topo : Array ExprRef)
    (memoPlain : Std.HashMap ExprRef (Poly4 p))
    (root : ExprRef) (heap : HashConsSt p) (origins : Array ExprRef) :
    ExprRef × HashConsSt p × Array ExprRef :=
  let (rootRank, hasFact, hasDef) := checkAstRank σ isBool isExcl defs topo root
  if rootRank != .nonRank1 then
    if !hasFact && rootRank != .quad then (root, heap, origins)
    else
      let plainMat? : Option (NormalQuadratic p) :=
        match memoPlain[root]? with
        | some f =>
          if (hasFact && isSimplePoly f) || (rootRank == .quad && Poly4.maxDeg f ≤ 1) then
            rowForPoly? f
          else none
        | none =>
          if rootRank == .quad then
            match (evalTopoBilin σ topo)[root]? with
            | some (.lin L) => some ⟨L, [(0, 1)], []⟩
            | _ => none
          else none
      match plainMat? with
      | some q => runWithOrigin root (materializeRow q) heap origins
      | none =>
        if hasFact && rootRank == .quad && hasDef && topo.size ≤ 64 then
          let memoDefs := evalTopoPoly4 σ isBool isExcl defs true topo
          match memoDefs[root]? with
          | some fDefs =>
            if Poly4.maxDeg fDefs ≤ 1 then
              match rowForPoly? fDefs with
              | some q => runWithOrigin root (materializeRow q) heap origins
              | none => (root, heap, origins)
            else (root, heap, origins)
          | none => (root, heap, origins)
        else (root, heap, origins)
  else
    let memoDefs := if defs.isEmpty then {} else evalTopoPoly4 σ isBool isExcl defs true topo
    let memoBilin := evalTopoBilin σ topo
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
          let tryBilin (bf? : Option (BilinForm p)) : Option (NormalQuadratic p) :=
            match bf? with
            | some bf =>
              if curRank == .nonRank1 then some bf.toRow
              else if curRank == .quad then
                match bf with
                | .lin L => some ⟨L, [(0, 1)], []⟩
                | .quad _ _ _ => none
              else none
            | none => none
          let mat? :=
            match tryMat memoPlain[r]? true with
            | some q => some q
            | none =>
              match tryBilin memoBilin[r]? with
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
  excl : CsExcl p
  defs : Std.HashMap ℕ (Poly4 p)
  prevPoly : Option (Poly4 p)

/-- Query mutual exclusion recorded in `st`. -/
def CsState.isExcl (st : CsState p) (u v : ℕ) : Bool :=
  st.excl.query u v

/-- Choose a wire definition for `root`, preferring a linearized expansion when available. -/
def selectStepDef? (σ : HashConsSt p) (isBool : ℕ → Bool) (isExcl : ℕ → ℕ → Bool)
    (defs : Std.HashMap ℕ (Poly4 p)) (topo : Array ExprRef) (root : ExprRef)
    (f : Poly4 p) : Option (ℕ × Poly4 p) :=
  match extractDef? f with
  | some (y, P) =>
    if Poly4.maxDeg f ≤ 1 then some (y, P)
    else if !defs.isEmpty && topo.size ≤ 64 then
      match (evalTopoPoly4 σ isBool isExcl defs true topo)[root]? with
      | some fDefs =>
        if Poly4.maxDeg fDefs ≤ 1 then
          match extractDef? fDefs with
          | some res => some res
          | none => some (y, P)
        else some (y, P)
      | none => some (y, P)
    else some (y, P)
  | none =>
    if !defs.isEmpty && topo.size ≤ 64 then
      match (evalTopoPoly4 σ isBool isExcl defs true topo)[root]? with
      | some fDefs => if Poly4.maxDeg fDefs ≤ 1 then extractDef? fDefs else none
      | none => none
    else none

/-- Process one assertion `root`, updating `st` with rewritten ref and newly justified facts. -/
def stepAssertion (σ : HashConsSt p) (st : CsState p) (root : ExprRef) : CsState p :=
  let ⟨eq0s, heap, origins, bools, excl, defs, prevPoly⟩ := st
  let isBool (b : ℕ) : Bool := bools[b]?.getD false
  let isExcl (u v : ℕ) : Bool := excl.query u v
  let topo := collectTopo σ root
  let memoPlain := evalTopoPoly4 σ isBool isExcl {} false topo
  let (root', heap, origins) :=
    rewriteAssertion σ isBool isExcl defs topo memoPlain root heap origins
  let eq0s := eq0s.push root'
  let (bools, excl, defs, prevPoly) :=
    match memoPlain[root]? with
    | none => (bools, excl, defs, none)
    | some f =>
      let bools := match bitWireOf? f with
        | some b => markBool bools b
        | none => bools
      let (bools, defs) := match prevPoly with
        | some fPrev =>
          match matchIsZeroPair? fPrev f with
          | some (o, _, _, _, _) => (markBool bools o, defs.erase o)
          | none => (bools, defs)
        | none => (bools, defs)
      let excl := match zeroProdOf? f with
        | some (u, v, _) => excl.addPair u v
        | none => excl
      let excl := (offsetFactorsOf f).foldl
        (fun ex (o, ENorm, δ, _) ↦ ex.addOffset o ENorm δ) excl
      let defPair? := selectStepDef? σ isBool isExcl defs topo root f
      let isBool' (b : ℕ) : Bool := bools[b]?.getD false
      let isExcl' (u v : ℕ) : Bool := excl.query u v
      let (bools, excl, defs) := match defPair? with
        | some (y, P) =>
          let bools :=
            if (Poly4.reduceEnv isBool' isExcl' (Poly4.sub (Poly4.mulRaw P P) P)).isEmpty then
              markBool bools y
            else bools
          let isBool'' (b : ℕ) : Bool := bools[b]?.getD false
          let excl := recordDerivedExcls isBool'' excl y P
          let defs := if defs.contains y then defs else defs.insert y P
          (bools, excl, defs)
        | none => (bools, excl, defs)
      (bools, excl, defs, some f)
  ⟨eq0s, heap, origins, bools, excl, defs, prevPoly⟩

/-- Rewrite `cs` using boolean idempotence, mutual exclusion and earlier definitions. -/
def runCs (cs : ConstraintSystem p) : ConstraintSystem p × (ExprRef → ExprRef) :=
  let initSize := cs.σ.size
  if foldIdx cs.eq0s true fun inside r _ ↦ inside && r < initSize then
    let init : CsState p :=
      ⟨.emptyWithCapacity cs.eq0s.size, cs.σ, #[], #[], CsExcl.empty, {}, none⟩
    let st := foldIdx cs.eq0s init fun st root _ ↦ stepAssertion cs.σ st root
    (⟨st.eq0s, st.heap⟩, fun r ↦ if r < initSize then r else st.origins[r - initSize]?.getD r)
  else (cs, fun r ↦ r)

end Clap.Opt.Inline
