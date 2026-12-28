import Clap.Compiler.Opt.Rows

/-!
# Degree four polynomials

Sparse polynomials of degree at most four over wire indices, with boolean clamping, substitution and
rank one factoring.
-/

namespace Clap.Opt

open ConstraintSystem

/-- Sorted list of wire indices at least one representing a monomial. -/
abbrev Monom := List ℕ

/-- Sparse polynomial over monomials in lexicographic order. -/
abbrev Poly4 (p : ℕ) := List (Monom × ZMod p)

/-- Maximum term count kept by bounded polynomial operations. -/
def maxPoly4Terms : ℕ := 128

namespace Monom

/-- Value of a monomial under wire assignment `w`. -/
def eval {p : ℕ} [Fact (Nat.Prime p)] (w : ℕ → ZMod p) : Monom → ZMod p
  | [] => 1
  | i :: rest => w i * eval w rest

/-- Lexicographic order on monomials. -/
def le : Monom → Monom → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && le as bs)

/-- Strict lexicographic order on monomials. -/
def lt (a b : Monom) : Bool :=
  a != b && le a b

/-- Product of two sorted monomials. -/
def mul (m₁ m₂ : Monom) : Monom :=
  m₁.merge m₂ (· ≤ ·)

end Monom

namespace Poly4

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Value of a polynomial under wire assignment `w`. -/
def eval (w : ℕ → ZMod p) : Poly4 p → ZMod p
  | [] => 0
  | (m, c) :: rest => c * Monom.eval w m + eval w rest

/-- Whether monomials are strictly increasing and all coefficients are nonzero. -/
def isCanonical : Poly4 p → Bool
  | [] => true
  | [(_, c)] => c.val != 0
  | (m₁, c) :: rest@((m₂, _) :: _) => c.val != 0 && Monom.lt m₁ m₂ && isCanonical rest

/-- Canonical form of a polynomial with equal monomials summed and zero terms dropped. -/
def canonical (f : Poly4 p) : Poly4 p :=
  if isCanonical f then f else sumSorted (f.mergeSort fun x y ↦ Monom.le x.1 y.1)

/-- Constant polynomial `k`. -/
def const (k : ZMod p) : Poly4 p :=
  if k.val == 0 then [] else [([], k)]

/-- Wire polynomial for index `i`, mapping wire zero to constant one. -/
def var (i : ℕ) : Poly4 p :=
  if i == 0 then [([], 1)] else [([i], 1)]

/-- Linear form converted to a canonical polynomial. -/
def ofCoeffs (a : Coefficients p) : Poly4 p :=
  canonical (a.map fun (i, c) ↦ (if i == 0 then [] else [i], c))

/-- Sum of two sorted polynomials. -/
def add (f g : Poly4 p) : Poly4 p :=
  sumSorted (f.merge g fun x y ↦ Monom.le x.1 y.1)

/-- Difference of two sorted polynomials. -/
def sub (f g : Poly4 p) : Poly4 p :=
  let _ : Neg (ZMod p) := inferInstance
  add f (g.map fun (m, c) ↦ (m, -c))

/-- Polynomial scaled by `k`. -/
def scale (k : ZMod p) (f : Poly4 p) : Poly4 p :=
  if k.val == 0 then [] else
  let _ : Mul (ZMod p) := inferInstance
  f.map fun (m, c) ↦ (m, k * c)

/-- Unbounded product of two polynomials. -/
def mulRaw (f g : Poly4 p) : Poly4 p :=
  let _ : Mul (ZMod p) := inferInstance
  canonical (f.flatMap fun (m₁, c₁) ↦ g.map fun (m₂, c₂) ↦ (Monom.mul m₁ m₂, c₁ * c₂))

/-- Maximum monomial degree in `f`. -/
def maxDeg (f : Poly4 p) : ℕ :=
  f.foldl (fun d (m, _) ↦ max d m.length) 0

/-- Bounded product of degree at most four and term count at most `maxPoly4Terms`. -/
def mul? (f g : Poly4 p) : Option (Poly4 p) :=
  if f.isEmpty || g.isEmpty then some []
  else if maxDeg f + maxDeg g > 4 || f.length * g.length > maxPoly4Terms * 4 then none
  else
    let h := mulRaw f g
    if h.length ≤ maxPoly4Terms && maxDeg h ≤ 4 then some h else none

/-- Polynomial `A * B - C` of a quadratic row. -/
def ofQuadratic (q : NormalQuadratic p) : Poly4 p :=
  sub (mulRaw (ofCoeffs q.A) (ofCoeffs q.B)) (ofCoeffs q.C)

/-- Whether wire `y` appears in any monomial of `f`. -/
def mentionsVar (y : ℕ) (f : Poly4 p) : Bool :=
  f.any fun (m, _) ↦ m.contains y

/-- Sorted distinct wire indices appearing in `f`. -/
def vars (f : Poly4 p) : List ℕ :=
  let raw := f.flatMap fun (m, _) ↦ m
  let sorted := raw.mergeSort (· ≤ ·)
  sorted.foldr (fun v acc ↦
    match acc with
    | u :: _ => if u == v then acc else v :: acc
    | [] => [v]) []

/-- Largest wire index appearing in `f`, or zero when constant. -/
def maxVar (f : Poly4 p) : ℕ :=
  f.foldl (fun acc (m, _) ↦ m.foldl max acc) 0

/-- Coefficient of monomial `m` in `f`, or zero when absent. -/
def coeffOf (m : Monom) (f : Poly4 p) : ZMod p :=
  match f.find? (fun (m', _) ↦ m' == m) with
  | some (_, c) => c
  | none => 0

/-- Collapse adjacent equal boolean wires in a monomial. -/
def reduceMonom (isBool : ℕ → Bool) : Monom → Monom
  | b₁ :: b₂ :: rest =>
    if b₁ == b₂ && isBool b₁ then reduceMonom isBool (b₁ :: rest)
    else b₁ :: reduceMonom isBool (b₂ :: rest)
  | m => m

/-- Reduce boolean exponents in `f` and recanonicalize. -/
def reduceBool (isBool : ℕ → Bool) (f : Poly4 p) : Poly4 p :=
  canonical (f.map fun (m, c) ↦ (reduceMonom isBool m, c))

/-- Whether a monomial contains two mutually exclusive wires. -/
def monomZero (isExcl : ℕ → ℕ → Bool) : Monom → Bool
  | [] => false
  | u :: rest => rest.any (isExcl u) || monomZero isExcl rest

/-- Drop mutually exclusive monomials, reduce boolean exponents and recanonicalize. -/
def reduceEnv (isBool : ℕ → Bool) (isExcl : ℕ → ℕ → Bool) (f : Poly4 p) : Poly4 p :=
  canonical (f.filterMap fun (m, c) ↦
    if monomZero isExcl m then none else some (reduceMonom isBool m, c))

/-- Substitute `y ↦ P` into a monomial, bounded by degree four and `maxPoly4Terms`. -/
def substMonom? (y : ℕ) (P : Poly4 p) : Monom → Option (Poly4 p)
  | [] => some [([], 1)]
  | v :: rest => do
    let tail ← substMonom? y P rest
    mul? (if v == y then P else [([v], 1)]) tail

/-- Substitute `y ↦ P` into `f`, failing on degree or term overflow. -/
def substVar? (y : ℕ) (P : Poly4 p) : Poly4 p → Option (Poly4 p)
  | [] => some []
  | (m, c) :: rest => do
    let pm ← substMonom? y P m
    let tail ← substVar? y P rest
    let res := add (scale c pm) tail
    if res.length ≤ maxPoly4Terms then some res else none

/-- Whether `a` is canonical with all wire indices below `numWires`. -/
def isCanonicalOver (numWires : ℕ) (a : Coefficients p) : Bool :=
  Opt.isCanonical a && a.all fun (i, _) ↦ i < numWires

/-- Whether `q` is canonical over `numWires` and represents `f` exactly. -/
def validateRow (numWires : ℕ) (f : Poly4 p) (q : NormalQuadratic p) : Bool :=
  isCanonicalOver numWires q.A &&
  isCanonicalOver numWires q.B &&
  isCanonicalOver numWires q.C &&
  (sub (ofQuadratic q) f).isEmpty

/-- Modular exponentiation `base ^ exp` over `ZMod p`. -/
def powMod (base : ZMod p) (exp : ℕ) : ZMod p :=
  let _ : Mul (ZMod p) := inferInstance
  go exp base 1
where
  go (e : ℕ) (b acc : ZMod p) : ZMod p :=
    if e == 0 then acc
    else
      let acc := if e % 2 == 1 then acc * b else acc
      go (e / 2) (b * b) acc
  termination_by e
  decreasing_by
    have hpos : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at *)
    exact Nat.div_lt_self hpos (by decide)

/-- Factor `n` into `(oddPart, twoExp)` using fuel. -/
private def factorTwos (n : ℕ) : ℕ × ℕ :=
  go n 0 (Nat.log2 n + 2)
where
  go (q s : ℕ) : ℕ → ℕ × ℕ
    | 0 => (q, s)
    | fuel + 1 =>
      if q % 2 == 0 && q > 0 then go (q / 2) (s + 1) fuel else (q, s)

/-- Find the least quadratic nonresidue below `limit`. -/
private def findNonResidue (half : ℕ) : Option (ZMod p) :=
  go 2 64
where
  go (z : ℕ) : ℕ → Option (ZMod p)
    | 0 => none
    | fuel + 1 =>
      if z ≥ p then none
      else
        let zv : ZMod p := z
        if (powMod zv half).val != 1 then some zv else go (z + 1) fuel

/-- Least `i` with `1 ≤ i < m` and `t ^ (2 ^ i) = 1`. -/
private def findOrder (t : ZMod p) (m : ℕ) : ℕ :=
  let _ : Mul (ZMod p) := inferInstance
  go 1 (t * t) m
where
  go (i : ℕ) (cur : ZMod p) : ℕ → ℕ
    | 0 => m
    | fuel + 1 =>
      if i ≥ m then m
      else if cur.val == 1 then i
      else go (i + 1) (cur * cur) fuel

/-- Repeated squaring `x ^ (2 ^ k)`. -/
private def sqPow (x : ZMod p) (k : ℕ) : ZMod p :=
  let _ : Mul (ZMod p) := inferInstance
  go x k
where
  go (cur : ZMod p) : ℕ → ZMod p
    | 0 => cur
    | n + 1 => go (cur * cur) n

/-- Square root in `ZMod p` via Tonelli-Shanks. -/
def sqrtMod? (a : ZMod p) : Option (ZMod p) :=
  let _ : Mul (ZMod p) := inferInstance
  if a.val == 0 then some 0
  else if p == 2 then some a
  else if p % 4 == 3 then
    let r := powMod a ((p + 1) / 4)
    if r * r == a then some r else none
  else
    let half := (p - 1) / 2
    if (powMod a half).val != 1 then none
    else
      let (q, s) := factorTwos (p - 1)
      match findNonResidue (p := p) half with
      | none => none
      | some z =>
        let c := powMod z q
        let t := powMod a q
        let r := powMod a ((q + 1) / 2)
        let r := tsLoop s c t r s
        if r * r == a then some r else none
where
  tsLoop (m : ℕ) (c t r : ZMod p) : ℕ → ZMod p
    | 0 => r
    | fuel + 1 =>
      let _ : Mul (ZMod p) := inferInstance
      if t.val == 1 then r
      else
        let i := findOrder t m
        if i ≥ m then r
        else
          let b := sqPow c (m - i - 1)
          let b2 := b * b
          tsLoop i b2 (t * b2) (r * b) fuel

/-- Coefficient of quadratic monomial `(min u v, max u v)` in `Q`. -/
private def coeffQ (Q : List ((ℕ × ℕ) × ZMod p)) (u v : ℕ) : ZMod p :=
  let key := if u ≤ v then (u, v) else (v, u)
  match Q.find? (fun (k, _) ↦ k == key) with
  | some (_, c) => c
  | none => 0

/-- Homogeneous quadratic part as a `Poly4`. -/
private def quadToPoly (Q : List ((ℕ × ℕ) × ZMod p)) : Poly4 p :=
  canonical (Q.map fun ((u, v), c) ↦ ([u, v], c))

/-- Factor homogeneous quadratic form `Q` into two homogeneous linear forms when rank one. -/
def factorHomogeneous? (Q : List ((ℕ × ℕ) × ZMod p)) : Option (Coefficients p × Coefficients p) :=
  let _ : Add (ZMod p) := inferInstance
  let _ : Sub (ZMod p) := inferInstance
  let _ : Mul (ZMod p) := inferInstance
  let rawVars := Q.flatMap fun ((u, v), _) ↦ [u, v]
  let sortedVars := rawVars.mergeSort (· ≤ ·)
  let qVars := sortedVars.foldr (fun v acc ↦
    match acc with
    | u :: _ => if u == v then acc else v :: acc
    | [] => [v]) []
  let qPoly := quadToPoly Q
  let check (a b : Coefficients p) : Option (Coefficients p × Coefficients p) :=
    let ac := Opt.canonical a
    let bc := Opt.canonical b
    if (sub (mulRaw (ofCoeffs ac) (ofCoeffs bc)) qPoly).isEmpty then some (ac, bc) else none
  match qVars with
  | [] => none
  | v0 :: rest =>
    -- Fast path one uses a cross-only variable with zero diagonal coefficient.
    match qVars.find? (fun v ↦ (coeffQ Q v v).val == 0) with
    | some v =>
      let bTerms := qVars.filterMap fun u ↦
        if u == v then none
        else
          let c := coeffQ Q u v
          if c.val == 0 then none else some (u, c)
      match bTerms with
      | [] => none
      | (u0, bu0) :: _ =>
        let invB := Opt.inv bu0
        let au0 := coeffQ Q u0 u0 * invB
        let bVal (w : ℕ) : ZMod p := if w == v then 0 else coeffQ Q w v
        let aTerms := qVars.filterMap fun w ↦
          let aw :=
            if w == v then (1 : ZMod p)
            else if w == u0 then au0
            else (coeffQ Q w u0 - au0 * bVal w) * invB
          if aw.val == 0 then none else some (w, aw)
        check aTerms bTerms
    | none =>
      -- Fast path two tests a rank-one symmetric square.
      let qvv := coeffQ Q v0 v0
      if p == 2 then
        let aTerms := qVars.filterMap fun u ↦
          let c := coeffQ Q u u
          if c.val == 0 then none else some (u, c)
        check aTerms aTerms
      else
        let inv2q := Opt.inv (2 * qvv)
        let symA := qVars.filterMap fun u ↦
          let au := if u == v0 then (1 : ZMod p) else coeffQ Q u v0 * inv2q
          if au.val == 0 then none else some (u, au)
        let symB := symA.map fun (u, au) ↦ (u, qvv * au)
        match check symA symB with
        | some res => some res
        | none =>
          -- General fallback solves a nondegenerate two-by-two block with Tonelli-Shanks.
          let discOf (u : ℕ) : ZMod p :=
            let quv := coeffQ Q v0 u
            quv * quv - 4 * qvv * coeffQ Q u u
          match rest.find? (fun u ↦ (discOf u).val != 0) with
          | none => none
          | some u0 =>
            let delta := discOf u0
            match sqrtMod? delta with
            | none => none
            | some s =>
              if s.val == 0 then none else
              let quv := coeffQ Q v0 u0
              let inv2 := Opt.inv (2 : ZMod p)
              let bu0 := (quv + s) * inv2
              let au0 := (quv - s) * inv2q
              let invS := Opt.inv s
              let aTerms := qVars.filterMap fun w ↦
                let aw :=
                  if w == v0 then (1 : ZMod p)
                  else if w == u0 then au0
                  else (coeffQ Q u0 w - au0 * coeffQ Q v0 w) * invS
                if aw.val == 0 then none else some (w, aw)
              let bTerms := qVars.filterMap fun w ↦
                let bw :=
                  if w == v0 then qvv
                  else if w == u0 then bu0
                  else (bu0 * coeffQ Q v0 w - qvv * coeffQ Q u0 w) * invS
                if bw.val == 0 then none else some (w, bw)
              check aTerms bTerms

/-- Coefficient of wire `i` in a canonical linear form, or zero when absent. -/
private def coeffLin (a : Coefficients p) (i : ℕ) : ZMod p :=
  match a.find? (fun (j, _) ↦ j == i) with
  | some (_, c) => c
  | none => 0

/-- Build a candidate row from homogeneous factors `(A_hom, B_hom)` and constant shifts `(α, β)`. -/
private def shiftedRow (A_hom B_hom L : Coefficients p) (α β : ZMod p) : NormalQuadratic p :=
  let _ : Add (ZMod p) := inferInstance
  let _ : Sub (ZMod p) := inferInstance
  let _ : Mul (ZMod p) := inferInstance
  let A := Opt.canonical (if α.val == 0 then A_hom else (0, α) :: A_hom)
  let B := Opt.canonical (if β.val == 0 then B_hom else (0, β) :: B_hom)
  let cConst := α * β
  let cTerms :=
    (if cConst.val == 0 then [] else [(0, cConst)]) ++
    Opt.scaled β A_hom ++
    Opt.scaled α B_hom ++
    Opt.negated L
  let C := Opt.canonical cTerms
  ⟨A, B, C⟩

/-- Total term count of a quadratic row. -/
def rowTerms (q : NormalQuadratic p) : ℕ :=
  q.A.length + q.B.length + q.C.length

/-- Choose the smaller candidate row, preferring empty `C` on ties. -/
private def betterRow (q₁ q₂ : NormalQuadratic p) : NormalQuadratic p :=
  let t₁ := rowTerms q₁
  let t₂ := rowTerms q₂
  if t₂ < t₁ || (t₂ == t₁ && q₂.C.isEmpty && !q₁.C.isEmpty) then q₂ else q₁

/-- Construct an unvalidated candidate R1CS row for a degree at most two polynomial. -/
private def toRowCand? (numWires : ℕ) (f : Poly4 p) : Option (NormalQuadratic p) :=
  if numWires == 0 then none
  else if f.any (fun (m, _) ↦ m.length > 2 || m.contains 0) then none
  else
    let (Q, Lraw) := f.foldl (init := ([], [])) fun (Q, L) (m, c) ↦
      match m with
      | [] => (Q, (0, c) :: L)
      | [u] => (Q, (u, c) :: L)
      | [u, v] => (((if u ≤ v then (u, v) else (v, u)), c) :: Q, L)
      | _ => (Q, L)
    let L := Opt.canonical Lraw
    if Q.isEmpty then
      some ⟨L, [(0, 1)], []⟩
    else
      match factorHomogeneous? Q with
      | none => none
      | some (A_hom, B_hom) =>
        let _ : Mul (ZMod p) := inferInstance
        let base := shiftedRow A_hom B_hom L 0 0
        let L_hom := L.filter (fun (i, _) ↦ i != 0)
        -- Try cancelling a variable exclusive to `A_hom` or `B_hom` by shifting the other factor.
        let tryShiftA : NormalQuadratic p :=
          match A_hom.find? (fun (v, _) ↦ (coeffLin B_hom v).val == 0) with
          | none => base
          | some (vA, a1) =>
            let β := coeffLin L_hom vA * Opt.inv a1
            let rem := Opt.canonical (L_hom ++ Opt.scaled (-β) A_hom)
            let α := match B_hom.find? (fun (v, _) ↦ (coeffLin A_hom v).val == 0) with
              | some (vB, b1) => coeffLin rem vB * Opt.inv b1
              | none =>
                match B_hom with
                | (vB, b1) :: _ => coeffLin rem vB * Opt.inv b1
                | [] => 0
            betterRow base (shiftedRow A_hom B_hom L α β)
        let tryShiftB : NormalQuadratic p :=
          match B_hom.find? (fun (v, _) ↦ (coeffLin A_hom v).val == 0) with
          | none => tryShiftA
          | some (vB, b1) =>
            let α := coeffLin L_hom vB * Opt.inv b1
            let rem := Opt.canonical (L_hom ++ Opt.scaled (-α) B_hom)
            let β := match A_hom.find? (fun (v, _) ↦ (coeffLin B_hom v).val == 0) with
              | some (vA, a1) => coeffLin rem vA * Opt.inv a1
              | none =>
                match A_hom with
                | (vA, a1) :: _ => coeffLin rem vA * Opt.inv a1
                | [] => 0
            betterRow tryShiftA (shiftedRow A_hom B_hom L α β)
        -- Also try shifting a shared variable when `A_hom` and `B_hom` have the same support.
        let best : NormalQuadratic p :=
          match A_hom with
          | (v, a1) :: _ =>
            let l1 := coeffLin L_hom v
            if l1.val == 0 then tryShiftB
            else
              let cand1 := shiftedRow A_hom B_hom L 0 (l1 * Opt.inv a1)
              let cand := betterRow tryShiftB cand1
              if p > 2 then
                let bv := coeffLin B_hom v
                if bv.val != 0 then
                  let inv2 := Opt.inv (2 : ZMod p)
                  betterRow cand (shiftedRow A_hom B_hom L (l1 * inv2 * Opt.inv bv) (l1 * inv2 * Opt.inv a1))
                else cand
              else cand
          | [] => tryShiftB
        some best

/-- Convert a degree at most two polynomial to a validated canonical R1CS row over `numWires`. -/
def toRow? (numWires : ℕ) (f : Poly4 p) : Option (NormalQuadratic p) :=
  match toRowCand? numWires f with
  | some q => if validateRow numWires f q then some q else none
  | none => none

end Poly4

end Clap.Opt
