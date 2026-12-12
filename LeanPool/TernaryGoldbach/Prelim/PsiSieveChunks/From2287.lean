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

/-- Prime counts and logarithm checkpoints from `782852370` through `783259562`. -/
def gs2287 : List (ℕ × ℕ × ℕ) := [(15912, 20478475015, 20478475020), (16486, 0, 0), (16363, 0, 0),
  (16485, 0, 0), (16322, 0, 0), (16670, 0, 0), (16834, 0, 0), (16916, 0, 0), (16732, 0, 0), (16015,
  0, 0), (16445, 0, 0), (16834, 0, 0), (17653, 0, 0), (17305, 0, 0), (17531, 0, 0), (17776, 0, 0),
  (17837, 0, 0), (17203, 0, 0), (17756, 0, 0), (18002, 0, 0), (17325, 0, 0), (17019, 0, 0), (16793,
  0, 0), (16978, 0, 0)]

theorem chunk2287 : resEqT (outerT3 2 1 1 10 782852370 782812323501296994 782814717152437324
  20478454672 20478454714 gs2287)
    783259562 783221160338207596 783223554422658061 20478974677 20478974713 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
