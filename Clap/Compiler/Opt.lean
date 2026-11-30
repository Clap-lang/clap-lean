import Clap.Compiler.Opt.Cfold
import Clap.Compiler.Opt.UnionFind
import Clap.Compiler.Opt.Duplicates
import Clap.Compiler.Opt.FreeRows
import Clap.Compiler.Opt.Compact

/-!
# Optimization passes

`Opt.all` lists every pass in the order they run.
-/

namespace Clap.Opt

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Every pass, in the order they run. -/
def all : List (Pass p) := [cfold, unionFind, duplicates, freeRows, compact]

/-- The passes that take settings -/
def configurable : List (String × (List String → Except String (Pass p))) :=
  [("unionFind", fun s ↦ do return UnionFind.pass (← UnionFind.Config.ofSettings s)),
   ("duplicates", fun s ↦ do return Duplicates.pass (← Duplicates.Config.ofSettings s))]

def byNames (names : List String) : Except String (List (Pass p)) := do
  let passes := all (p := p)
  let takers := configurable (p := p)
  let chosen ← names.mapM fun name ↦ do
    match name.splitOn ":" with
    | [] | "" :: _ => throw "an empty pass name"
    | base :: settings =>
      let some pass := passes.find? (·.name == base)
        | throw s!"unknown pass {base}, the passes are {", ".intercalate (passes.map (·.name))}"
      match settings, takers.lookup base with
      | [], _ => return pass
      | [s], some make => make (s.splitOn ",")
      | _, some _ => throw s!"{base} takes one list of settings, not {name}"
      | _, none => throw s!"only {" and ".intercalate (takers.map (·.1))} take settings, not {base}"
  passes.filterMapM fun pass ↦
    match chosen.filter (·.name == pass.name) with
    | [] => pure none
    | [one] => pure (some one)
    | _ => throw s!"pass {pass.name} is named more than once"

end Clap.Opt
