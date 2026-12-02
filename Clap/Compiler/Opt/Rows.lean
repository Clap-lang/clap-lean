import Clap.Compiler.Opt.Pass

/-!
# Rows

Linear forms in canonical order, and wire substitution as a union-find.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Strictly increasing wires and no zero coefficient. -/
def isCanonical : Coefficients p → Bool
  | [] => true
  | [(_, c)] => c.val != 0
  | (i, c) :: rest@((j, _) :: _) => c.val != 0 && i < j && isCanonical rest

/-- Terms sorted by key, with the terms of each key summed and zero terms dropped. -/
@[inline] def sumSorted {κ : Type} [BEq κ] (a : List (κ × ZMod p)) : List (κ × ZMod p) :=
  let _ : Add (ZMod p) := inferInstance
  let summed := a.foldl (init := []) fun acc (i, c) ↦
    match acc with
    | (j, d) :: rest => if i == j then (j, d + c) :: rest else (i, c) :: acc
    | [] => [(i, c)]
  (summed.filter (·.2.val != 0)).reverse

/-- `a` sorted by wire, with the terms of each wire summed and zero terms dropped. -/
def canonical (a : Coefficients p) : Coefficients p :=
  if isCanonical a then a else sumSorted (a.mergeSort fun x y ↦ x.1 ≤ y.1)

/-- `a` with each wire `i` replaced by `θ i`. -/
def substCoeffs (θ : ℕ → Coefficients p) (a : Coefficients p) : Coefficients p :=
  let _ : Mul (ZMod p) := inferInstance
  canonical (a.flatMap fun (i, c) ↦ (θ i).map fun (j, d) ↦ (j, c * d))

/-- A linear form for some wires, each other wire stands for itself. -/
structure Subst (p : ℕ) where
  forms : Array (Option (Coefficients p))

namespace Subst

/-- The form of wire `i`. -/
def apply (θ : Subst p) (i : ℕ) : Coefficients p := (θ.forms[i]?.join).getD [(i, 1)]

/-- `a` under `θ`, in canonical order. -/
def coeffs (θ : Subst p) (a : Coefficients p) : Coefficients p :=
  if a.any fun (i, _) ↦ (θ.forms[i]?.join).isSome then
    let one : ZMod p := 1
    substCoeffs (fun i ↦ (θ.forms[i]?.join).getD [(i, one)]) a
  else canonical a

/-- `q` under `θ`. -/
def row (θ : Subst p) (q : NormalQuadratic p) : NormalQuadratic p :=
  ⟨θ.coeffs q.A, θ.coeffs q.B, θ.coeffs q.C⟩

/-- `θ` with the form of `i`, and of every wire it reaches, over wires that are not replaced. The
wires a form reaches are rewritten first. -/
def find (θ : Subst p) (i : ℕ) : Subst p :=
  match θ.forms[i]?.join with
  | some f =>
    if f.any fun (j, _) ↦ (θ.forms[j]?.join).isSome then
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

end Subst

/-- The constant of a form that has no other wire. -/
def constantOf? (a : Coefficients p) : Option (ZMod p) :=
  match a with
  | [] => some 0
  | [(0, k)] => some k
  | _ => none

/-- Whether a form is the constant 0. -/
def isZeroForm (a : Coefficients p) : Bool :=
  match a with
  | [] => true
  | [(0, k)] => k.val == 0
  | _ => false

/-- `a` times `k`, without zero terms. -/
def scaled (k : ZMod p) (a : Coefficients p) : Coefficients p :=
  let _ : Mul (ZMod p) := inferInstance
  (a.map fun (i, c) ↦ (i, k * c)).filter (·.2.val != 0)

/-- `-a`, without zero terms. -/
def negated (a : Coefficients p) : Coefficients p :=
  let _ : Neg (ZMod p) := inferInstance
  (a.map fun (i, c) ↦ (i, -c)).filter (·.2.val != 0)

/-- `x * y` as a linear form, when `x` or `y` is constant. -/
def mulLinear? (x y : Coefficients p) : Option (Coefficients p) :=
  match constantOf? x, constantOf? y with
  | some k, _ => some (scaled k y)
  | none, some k => some (scaled k x)
  | none, none => none

/-- The terms of `A * B - C`, when `A` or `B` is constant. -/
def linearForm? (A B C : Coefficients p) : Option (Coefficients p) :=
  (mulLinear? A B).map (· ++ negated C)

/-- `c⁻¹`, without inverting `1` or `-1`. -/
def inv (c : ZMod p) : ZMod p :=
  if c.val == 1 || c.val + 1 == p then c else c⁻¹

/-- `a` scaled so its first coefficient is 1, and the scale. -/
def monic {κ : Type} (a : List (κ × ZMod p)) : List (κ × ZMod p) × ZMod p :=
  match a with
  | [] => ([], 1)
  | (_, c) :: _ =>
    let k := inv c
    if k.val == 1 then (a, k) else
    let _ : Mul (ZMod p) := inferInstance
    (a.map fun (m, d) ↦ (m, k * d), k)

/-- The wires of `q`, once each, by stamping them in `mark`. -/
def wiresOf (mark : Array ℕ) (stamp : ℕ) (q : NormalQuadratic p) : List ℕ × Array ℕ :=
  let add (acc : List ℕ × Array ℕ) (a : Coefficients p) := a.foldl (init := acc)
    fun (ws, mark) (i, _) ↦
      if mark[i]?.getD 0 == stamp then (ws, mark) else (i :: ws, mark.setIfInBounds i stamp)
  add (add (add ([], mark) q.A) q.B) q.C

/-- The number of rows each wire is in. -/
def usesOf (numWires : ℕ) (rows : Array (NormalQuadratic p)) : Array ℕ :=
  (foldIdx rows (Array.replicate numWires 0, Array.replicate numWires 0) fun (uses, mark) q j ↦
    let (ws, mark) := wiresOf mark (j + 1) q
    (ws.foldl (fun uses i ↦ uses.modify i (· + 1)) uses, mark)).1

namespace Subst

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

/-- The coefficients as numbers. -/
def key (a : Coefficients p) : List (ℕ × ℕ) :=
  a.map fun (i, c) ↦ (i, c.val)

end Clap.Opt
