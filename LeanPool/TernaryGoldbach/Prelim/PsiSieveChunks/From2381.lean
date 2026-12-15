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

/-- Prime counts and logarithm checkpoints from `821641102` through `822063798`. -/
def gs2381 : List (ℕ × ℕ × ℕ) := [(25668, 20526845479, 20526845484), (25742, 0, 0), (27228, 0, 0),
  (27190, 0, 0), (27042, 0, 0), (26156, 0, 0), (26242, 0, 0), (26090, 0, 0), (26248, 0, 0), (25938,
  0, 0), (26444, 0, 0), (26470, 0, 0), (26282, 0, 0), (26278, 0, 0), (26658, 0, 0), (27020, 0, 0)]

theorem chunk2381 : resEqT (outerT3 2 1 1 10 821641102 821615780184916225 821618232012369661
  20526814226 20526814261 gs2381)
    822063798 822037180104278365 822039632592151644 20527328546 20527328581 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
