import Clap.Compiler.Opt.Rows

/-!
# Union-find basics

The configuration
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace UnionFind

/-- How gate operands are compared. -/
inductive Operands where
  /-- by heap ref -/
  | refs
  /-- by structure under the replacements so far -/
  | canonical
  /-- by linear form under the replacements so far, by structure otherwise -/
  | linear
  /-- by polynomial of degree at most 2 under the replacements so far, by structure otherwise -/
  | poly
  deriving BEq, Repr

structure Config where
  /-- how gate operands are compared -/
  operands : Operands := .poly
  /-- a gate with the kind, parameters and operands of an earlier gate repeats its wires -/
  repeated : Bool := true
  /-- gates whose operands are constant become their values -/
  constants : Bool := true
  /-- two gates of one kind on equal operands share the outputs their kind's rule names -/
  overlap : Bool := true
  /-- rows `x = c * y` and `x = k` replace `x` -/
  rowEqualities : Bool := true
  /-- linear rows replace a wire by a form of several terms -/
  elimination : Bool := true
  /-- the most terms of the form an eliminated wire becomes -/
  eliminationTerms : ℕ := 16
  /-- which wire a linear row eliminates -/
  pivot : Pivot := .fewestUses
  /-- elimination may replace a wire in a factor of a quadratic row -/
  factors : Bool := true
  /-- linear forms with more terms compare by structure -/
  maxTerms : ℕ := 512
  /-- polynomials with more monomials compare by structure -/
  polyTerms : ℕ := 64
  /-- at most this many rounds of the finders -/
  rounds : ℕ := 8
  deriving BEq, Repr

/-- Repeated gates, gates on constants and simple rows. -/
def Config.unionFind : Config := { operands := .linear, overlap := false, elimination := false }

/-- How elimination turns a linear row into a replacement. -/
def Config.policy (config : Config) : Policy := { pivot := config.pivot, maxRest := config.eliminationTerms, factors := config.factors }

/-- What an equality comes from. -/
inductive Why where
  /-- gate `gate` repeats gate `first` -/
  | repeated (gate first : ℕ)
  /-- the operands of gate `gate` are constant -/
  | constant (gate : ℕ)
  /-- gate `gate` overlaps the earlier gate `other` -/
  | overlap (gate other : ℕ)
  /-- row `row` -/
  | row (row : ℕ)
  /-- row `row`, by elimination -/
  | eliminated (row : ℕ)
  deriving BEq, Repr

/-- An equality `terms = 0` between wires. -/
structure Equality (p : ℕ) where
  terms : Coefficients p
  why : Why

/-- What the substitution comes from. -/
structure Stats where
  /-- each repeated gate and the earlier gate it repeats -/
  merges : Array (ℕ × ℕ) := #[]
  /-- the gates evaluated on constant operands -/
  constants : Array ℕ := #[]
  /-- each gate and the earlier gate it overlaps -/
  overlaps : Array (ℕ × ℕ) := #[]
  /-- the rows whose equality replaced a wire -/
  equalities : Array ℕ := #[]
  /-- the rows that eliminated a wire -/
  eliminations : Array ℕ := #[]
  /-- the rounds the finders ran -/
  rounds : ℕ := 0

/-- `a` with `x` unless `x` is its last element. -/
private def pushNew {α : Type} [BEq α] (a : Array α) (x : α) : Array α :=
  if a.back? == some x then a else a.push x

/-- `stats` with the source of an equality that replaced a wire. -/
def Stats.record (stats : Stats) : Why → Stats
  | .repeated g first => { stats with merges := pushNew stats.merges (g, first) }
  | .constant g => { stats with constants := pushNew stats.constants g }
  | .overlap g other => { stats with overlaps := pushNew stats.overlaps (g, other) }
  | .row i => { stats with equalities := pushNew stats.equalities i }
  | .eliminated i => { stats with eliminations := pushNew stats.eliminations i }

/-- Whether the rows of `gate` force its slots from its operands, except inverses that only their
own rows read. -/
def forced (gate : Gate) : Bool :=
  match gate with
  | .num2bits w _ => w ≤ p.log2
  | .fpmul w k .. => 2 * w + Nat.clog 2 (2 * k - 1) + 4 ≤ p.log2
  | _ => true

/-- A gate's kind and parameters. -/
def shape : Gate → ℕ × List ℕ
  | .eq0 _ => (0, [])
  | .share _ => (1, [])
  | .isZero _ => (2, [])
  | .num2bits w _ => (3, [w])
  | .fpmul w k .. => (4, [w, k])

/-- A gate as the finders see it, under the replacements so far. -/
structure GateView (p : ℕ) where
  gate : Gate
  /-- the index of the gate in the circuit -/
  index : ℕ
  /-- the first wire of its slots -/
  start : ℕ
  args : List ExprRef
  /-- a key for each operand, equal keys mean equal values -/
  ids : List ℕ
  /-- the linear form of each operand, if it has one -/
  forms : List (Option (Coefficients p))

/-- A finder that proposes equalities from each gate in order. -/
structure GateFinder (p : ℕ) where
  /-- whether it reads the operand keys -/
  readsIds : Bool := false
  /-- whether it reads the operand forms -/
  readsForms : Bool := false
  State : Type
  init : State
  step : Source p → GateView p → State → Array (Equality p) × State

/-- A finder that reads each row that is linear under the replacements so far as an equality. -/
structure RowFinder where
  /-- how the equality becomes a replacement -/
  policy : Policy := {}
  /-- what the equality of row `i` comes from -/
  why : ℕ → Why

end UnionFind

end Clap.Opt
