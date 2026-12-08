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

/-- Prime counts and logarithm checkpoints from `781213343` through `781625879`. -/
def gs2283 : List (ℕ × ℕ × ℕ) := [(14088, 20476376868, 20476376873), (14109, 0, 0), (14272, 0, 0),
  (14109, 0, 0), (14355, 0, 0), (14334, 0, 0), (14723, 0, 0), (15317, 0, 0), (15112, 0, 0), (15460,
  0, 0), (15460, 0, 0), (15215, 0, 0), (15460, 0, 0), (16034, 0, 0), (17140, 0, 0), (17549, 0, 0),
  (17016, 0, 0), (17324, 0, 0), (17119, 0, 0), (17181, 0, 0), (17037, 0, 0), (16894, 0, 0), (16935,
  0, 0), (16669, 0, 0), (17037, 0, 0), (16587, 0, 0)]

theorem chunk2283 : resEqT (outerT3 2 1 1 10 781213343 781171531172090324 781173923217732367
  20476358814 20476358858 gs2283)
    781625879 781586325893830533 781588718353388248 20476886748 20476886791 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
