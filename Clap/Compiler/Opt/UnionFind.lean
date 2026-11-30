import Clap.Compiler.Opt.UnionFind.Keys
import Clap.Compiler.Opt.UnionFind.Repeated
import Clap.Compiler.Opt.UnionFind.Constants
import Clap.Compiler.Opt.UnionFind.Overlap
import Clap.Compiler.Opt.UnionFind.RowEqualities
import Clap.Compiler.Opt.UnionFind.Elimination
import Clap.Compiler.Opt.UnionFind.Settings
import Clap.Model.WitnessGenerator.toWg

/-!
# Union-find

`unionFind` replaces wires that hold the same value by one of them. Finders propose equalities
between wires, and a union-find collects them in rounds. ONE and the inputs are never replaced.
Each finder can be switched off.
-/

namespace Clap.Opt

open ConstraintSystem

variable {p : ℕ} [Fact (Nat.Prime p)]

namespace UnionFind

/-- The gate finders the config switches on, in the order they run. -/
def Config.gateFinders (config : Config) : List (GateFinder p) :=
  (if config.repeated then [UnionFind.repeated] else []) ++
    (if config.constants then [UnionFind.constants] else []) ++
    (if config.overlap then [UnionFind.overlap] else [])

/-- The row finders the config switches on, in the order they run. -/
def Config.rowFinders (config : Config) : List RowFinder :=
  (if config.rowEqualities then [UnionFind.rowEqualities] else []) ++
    (if config.elimination then [UnionFind.elimination config.policy] else [])

/-- A gate finder and its state. -/
structure Running (p : ℕ) where
  finder : GateFinder p
  state : finder.State

/-- `acc` with the equalities added, and the ones that replaced a wire recorded. -/
def propose (numInputs : ℕ) (acc : Subst p × Stats) (eqs : Array (Equality p)) : Subst p × Stats :=
  if eqs.isEmpty then acc else
  foldIdx eqs acc fun (θ, stats) e _ ↦
    let (θ, changed) := θ.union numInputs {} {} e.terms
    (θ, if changed then stats.record e.why else stats)

/-- Each running finder on one gate, in order. -/
def stepAll (source : Source p) (numInputs : ℕ) (view : GateView p) :
    List (Running p) → Subst p × Stats → List (Running p) × (Subst p × Stats)
  | [], acc => ([], acc)
  | ⟨F, state⟩ :: rest, acc =>
    let (eqs, state) := F.step source view state
    let (rest, acc) := stepAll source numInputs view rest (propose numInputs acc eqs)
    (⟨F, state⟩ :: rest, acc)

/-- The gate finders on each gate in order, each equality added as soon as it is proposed. -/
def gatesPhase (config : Config) (source : Source p) (numInputs : ℕ) (finders : List (GateFinder p)) (acc : Subst p × Stats) : Subst p × Stats :=
  let σ := source.cs.σ
  let one : ZMod p := 1
  let walk := finders.any fun F ↦ F.readsForms || (F.readsIds && config.operands != .refs)
  let running : List (Running p) := finders.map fun F ↦ ⟨F, F.init⟩
  let (θ, stats, _) := foldIdx source.circuit (acc.1, acc.2, ({} : Keys p), running, numInputs + 1)
    fun (θ, stats, keys, running, start) gate g ↦
      let args := WitnessGenerator.gateArgs gate
      let (keys, θ) := if walk then
          let hi := min σ.size (args.foldl (fun m r ↦ max m (r + 1)) 0)
          foldRange keys.ids.size hi (keys, θ) (walkNode config σ one)
        else (keys, θ)
      let view : GateView p := {
        gate, index := g, start, args
        ids := if config.operands == .refs then args.map (σ.size + ·)
          else args.map fun r ↦ keys.ids[r]?.getD (σ.size + r)
        forms := args.map fun r ↦ keys.forms[r]?.join }
      let (running, (θ, stats)) := stepAll source numInputs view running (θ, stats)
      (θ, stats, keys, running, start + gateSlots gate)
  (θ, stats)

/-- A row finder, what its policy reads about the wires, and for each row the wires whose
replacement can change its next visit, `none` before the first. -/
structure RowRun where
  finder : RowFinder
  info : WireInfo
  seen : Array (Option (List ℕ))

/-- The wires of `a` past the inputs, then `acc`. -/
def wiresPast (numInputs : ℕ) (a : Coefficients p) (acc : List ℕ) : List ℕ :=
  a.foldl (fun ws (i, _) ↦ if numInputs < i then i :: ws else ws) acc

/-- Whether no wire of `ws` is replaced. -/
def unreplaced (θ : Subst p) (ws : List ℕ) : Bool := ws.all fun w ↦ (θ.forms[w]?.join).isNone

/-- Whether each wire is in a factor of a row that is quadratic under `θ`, and `θ` with those
factors resolved. -/
def factorWires (rows : Rows p) (θ : Subst p) : Array Bool × Subst p :=
  let flag (inFactor : Array Bool) (a : Coefficients p) :=
    a.foldl (fun inFactor (i, _) ↦ inFactor.setIfInBounds i true) inFactor
  foldIdx rows.rows (Array.replicate rows.numWires false, θ) fun (inFactor, θ) q _ ↦
    let (A, θ) := θ.resolveCoeffs q.A
    let (B, θ) := θ.resolveCoeffs q.B
    (if (mulLinear? A B).isSome then inFactor else flag (flag inFactor A) B, θ)

/-- Row `q` under `θ` as an equality of `F` when it is linear, with the wires whose replacement can change the outcome. -/
def visitRow (numInputs : ℕ) (F : RowFinder) (info : WireInfo) (θ : Subst p) (stats : Stats) (q : NormalQuadratic p) (i : ℕ) : Subst p × Stats × List ℕ :=
  let (A, θ) := θ.resolveCoeffs q.A
  let (B, θ) := θ.resolveCoeffs q.B
  match linearForm? A B q.C with
  | none => (θ, stats, wiresPast numInputs A (wiresPast numInputs B []))
  | some L =>
    let (d, θ) := θ.resolveCoeffs L
    match θ.solve numInputs F.policy info d with
    | (θ, true) => (θ, stats.record (F.why i), [])
    | (θ, false) => (θ, stats, wiresPast numInputs d [])

/-- Each row finder on every row in order, each row with its factors under the replacements so
far. A row whose wires were not replaced since its last visit is skipped. -/
def rowsPhase (rows : Rows p) : List RowRun → Subst p × Stats → List RowRun × (Subst p × Stats)
  | [], acc => ([], acc)
  | ⟨F, info, seen⟩ :: rest, (θ, stats) =>
    let skips := F.policy.factors
    let (info, θ) := if skips then (info, θ) else
      let (inFactor, θ) := factorWires rows θ
      ({ info with inFactor }, θ)
    let (θ, stats, seen) := foldIdx rows.rows (θ, stats, seen) fun (θ, stats, seen) q i ↦
      if skips && (match seen[i]? with | some (some ws) => unreplaced θ ws | _ => false) then
        (θ, stats, seen)
      else
        let (θ, stats, ws) := visitRow rows.numInputs F info θ stats q i
        (θ, stats, if skips then seen.set! i (some ws) else seen)
    let (rest, acc) := rowsPhase rows rest (θ, stats)
    (⟨F, info, seen⟩ :: rest, acc)

/-- The substitution for `rows`, and where it comes from. Rounds of the finders run until a round
replaces no new wire. The gate finders run only on the circuit's own rows, on the wires the
lowering gave its slots. -/
def build (config : Config) (source : Source p) (rows : Rows p) : Subst p × Stats :=
  let slots := source.lowered &&
    rows.numWires == foldIdx source.circuit (rows.numInputs + 1) (fun n gate _ ↦
      n + gateSlots gate) &&
    rows.rows.size == foldIdx source.circuit 0 fun n gate _ ↦ n + gateAssertions gate
  let uses := if config.elimination && config.pivot == .fewestUses then
      usesOf rows.numWires rows.rows
    else #[]
  let runs := config.rowFinders.map fun F ↦
    ({ finder := F, info := { uses := if F.policy.pivot == .fewestUses then uses else #[] },
       seen := if F.policy.factors then .replicate rows.rows.size none else #[] } : RowRun)
  let (θ, stats) := go (if slots then config.gateFinders else []) config.rounds runs
    ⟨.replicate rows.numWires none⟩ {} 0
  (θ.flatten, stats)
where
  go (gates : List (GateFinder p)) : ℕ → List RowRun → Subst p → Stats → ℕ → Subst p × Stats
    | 0, _, θ, stats, _ => (θ, stats)
    | n + 1, runs, θ, stats, before =>
      let acc := if gates.isEmpty then (θ, stats)
        else gatesPhase config source rows.numInputs gates (θ, stats)
      let (runs, θ, stats) := rowsPhase rows runs acc
      let stats := { stats with rounds := stats.rounds + 1 }
      let after := θ.size
      if after == before then (θ, stats) else go gates n runs θ stats after

/-- The rows under the substitution, with where the rows come from and the stats. -/
def runStats (config : Config) (source : Source p) (rows : Rows p) : Rows p × RowsOrigin × Stats :=
  let (θ, stats) := build config source rows
  ({ rows with rows := mapLoop rows.rows θ.row }, .id, stats)

/-- The rows under the substitution. -/
def run (config : Config) (source : Source p) (rows : Rows p) : Rows p × RowsOrigin :=
  let (out, origin, _) := runStats config source rows
  (out, origin)

/-- The pass with this configuration. -/
def pass (config : Config := {}) : Pass p := { name := "unionFind", rows := run config, keepsWires := true }

end UnionFind

def unionFind : Pass p := UnionFind.pass {}

end Clap.Opt
