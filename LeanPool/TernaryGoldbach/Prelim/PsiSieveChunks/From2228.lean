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

/-- Prime counts and logarithm checkpoints from `759008125` through `759422820`. -/
def gs2228 : List (ℕ × ℕ × ℕ) := [(14477, 20447542111, 20447542116), (14171, 0, 0), (15152, 0, 0),
  (15254, 0, 0), (15234, 0, 0), (15050, 0, 0), (15091, 0, 0), (15418, 0, 0), (15562, 0, 0), (15479,
  0, 0), (15929, 0, 0), (15807, 0, 0), (15480, 0, 0), (15111, 0, 0), (15316, 0, 0), (15398, 0, 0),
  (15213, 0, 0), (14560, 0, 0), (14437, 0, 0), (14477, 0, 0), (15112, 0, 0), (15684, 0, 0), (15663,
  0, 0), (16073, 0, 0), (16339, 0, 0), (16829, 0, 0), (16379, 0, 0)]

theorem chunk2228 : resEqT (outerT3 2 1 1 10 759008125 758967502434097472 758969873673252049
  20447523021 20447523060 gs2228)
    759422820 759384207867464020 759386579519999728 20448069231 20448069280 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
