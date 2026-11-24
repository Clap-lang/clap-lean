import Clap.Compiler.Opt.Cfold

/-!
# Optimization passes

`Opt.all` lists every pass in the order they run. `compile`, `compileWithWitness` and `writeR1CS`
run the passes they are given, none by default.
-/

namespace Clap.Opt

variable {p : ℕ}

/-- Every pass, in the order they run. -/
def all : List (Pass p) := [cfold]

/-- The passes of `all` with these names, in the order of `all`. -/
def byNames (names : List String) : Except String (List (Pass p)) := do
  let known := (all (p := p)).map (·.name)
  for name in names do
    unless known.contains name do
      throw s!"unknown pass {name}, the passes are {", ".intercalate known}"
  return (all (p := p)).filter (names.contains ·.name)

end Clap.Opt
