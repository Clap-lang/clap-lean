import Clap.Model.Ref.ToCs

namespace Clap.Test.R1CS.Remap

open Clap.ConstraintSystem

/-! ### fpmul

`fpMul_impl` and `WitnessGenerator.fpMulUnsafe` lay a block out the same way, with the output `r`
in the middle: for w = 4, k = 2 it starts at slot 3·2·4 + 3 + 2·5 = 37 of the block's 82 (the last
2 are `check_lt`'s shared flags). -/

example : offsetIdx #[.fpmul 4 2 #v[0, 0] #v[0, 0] #v[0, 0], .share 0] 0 == 37 &&
    offsetIdx #[.fpmul 4 2 #v[0, 0] #v[0, 0] #v[0, 0], .share 0] 1 == 38 &&
    offsetIdx #[.fpmul 4 2 #v[0, 0] #v[0, 0] #v[0, 0], .share 0] 2 == 82 := by native_decide
-- The old remap put r at 51 and 52.
example : offsetIdxRef #[.fpmul 4 2 #v[0, 0] #v[0, 0] #v[0, 0], .share 0] 0 == 51 := by
  native_decide

end Clap.Test.R1CS.Remap
