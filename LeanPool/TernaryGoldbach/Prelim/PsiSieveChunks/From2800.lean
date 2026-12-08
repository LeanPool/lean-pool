/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `994550817` through `994953690`. -/
def gs2800 : List (ℕ × ℕ × ℕ) := [(29337, 20717831248, 20717831253), (29565, 0, 0), (28861, 0, 0),
  (28882, 0, 0), (28529, 0, 0), (29110, 0, 0), (28571, 0, 0), (28343, 0, 0), (28799, 0, 0), (28509,
  0, 0), (28530, 0, 0), (29047, 0, 0), (28634, 0, 0), (28156, 0, 0)]

theorem chunk2800 : resEqT (outerT3 2 1 1 10 994550817 994517081707645629 994519761753629542
  20717801737 20717801768 gs2800)
    994953690 994919466511970705 994922147120152810 20718206737 20718206765 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
