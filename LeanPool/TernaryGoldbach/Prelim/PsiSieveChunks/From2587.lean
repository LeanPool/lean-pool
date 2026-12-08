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

/-- Prime counts and logarithm checkpoints from `906489353` through `906898985`. -/
def gs2587 : List (ℕ × ℕ × ℕ) := [(13283, 20625104494, 20625104499), (13345, 0, 0), (13510, 0, 0),
  (13510, 0, 0), (13654, 0, 0), (13159, 0, 0), (13221, 0, 0), (13799, 0, 0), (14417, 0, 0), (14315,
  0, 0), (14438, 0, 0), (14500, 0, 0), (14314, 0, 0), (14150, 0, 0), (14541, 0, 0), (14294, 0, 0),
  (14252, 0, 0), (14047, 0, 0), (13778, 0, 0), (14149, 0, 0), (14274, 0, 0), (14232, 0, 0), (14314,
  0, 0), (14315, 0, 0), (14809, 0, 0), (15119, 0, 0), (14851, 0, 0), (14542, 0, 0), (14500, 0, 0)]

theorem chunk2587 : resEqT (outerT3 2 1 1 10 906489353 906442420442361113 906444987913833422
  20625089824 20625089862 gs2587)
    906898985 906852884685899742 906855452468160653 20625541609 20625541650 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
