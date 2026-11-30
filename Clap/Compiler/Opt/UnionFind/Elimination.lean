import Clap.Compiler.Opt.UnionFind.Basic

/-!
# Elimination

The row finder that eliminates a wire with each linear row.
-/

namespace Clap.Opt

namespace UnionFind

/-- Each row that is linear is an equality, which replaces the wire `policy` picks. -/
def elimination (policy : Policy) : RowFinder where
  policy
  why := .eliminated

end UnionFind

end Clap.Opt
