import Clap.Compiler.Opt.UnionFind.Basic
import Clap.Compiler.Opt.Settings

/-!
# Settings by name

The settings that build a configuration from names like `+overlap` or `cap=32`.
TODO: better documentation of all settings for union-find
-/

namespace Clap.Opt

namespace UnionFind

/-- The settings of `unionFind`, with `union-find` for `Config.unionFind`. -/
def settings : Settings Config where
  pass := "unionFind"
  switches :=
    [("repeated", fun on c ↦ { c with repeated := on }),
     ("constants", fun on c ↦ { c with constants := on }),
     ("overlap", fun on c ↦ { c with overlap := on }),
     ("equalities", fun on c ↦ { c with rowEqualities := on }),
     ("elimination", fun on c ↦ { c with elimination := on }),
     ("factors", fun on c ↦ { c with factors := on })]
  choices :=
    [("operands",
       [("poly", ({ · with operands := .poly })), ("linear", ({ · with operands := .linear })),
        ("canonical", ({ · with operands := .canonical })),
        ("refs", ({ · with operands := .refs }))]),
     ("pivot",
       [("fewest", ({ · with pivot := .fewestUses })),
        ("largest", ({ · with pivot := .largest }))])]
  numbers :=
    [("cap", fun n c ↦ { c with eliminationTerms := n }),
     ("polyterms", fun n c ↦ { c with polyTerms := n }),
     ("maxterms", fun n c ↦ { c with maxTerms := n }),
     ("rounds", fun n c ↦ { c with rounds := n })]
  presets := [("union-find", Config.unionFind)]

/-- The default configuration with these settings applied in order. -/
def Config.ofSettings (names : List String) : Except String Config :=
  settings.apply {} names

end UnionFind

end Clap.Opt
