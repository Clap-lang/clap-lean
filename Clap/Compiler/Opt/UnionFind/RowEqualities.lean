import Clap.Compiler.Opt.UnionFind.Basic

/-!
# Row equalities

The row finder that reads each linear row as an equality.
-/

namespace Clap.Opt

namespace UnionFind

/-- Each row that is linear is an equality, which replaces a wire when the rest is one term. -/
def rowEqualities : RowFinder where
  why := .row

end UnionFind

end Clap.Opt
