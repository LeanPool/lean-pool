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

/-- Prime counts and logarithm checkpoints from `892685557` through `893101995`. -/
def gs2553 : List (ℕ × ℕ × ℕ) := [(16591, 20609763540, 20609763545), (17169, 0, 0), (17395, 0, 0),
  (17292, 0, 0), (17148, 0, 0), (17107, 0, 0), (17313, 0, 0), (18096, 0, 0), (17663, 0, 0), (18240,
  0, 0), (18488, 0, 0), (18859, 0, 0), (18920, 0, 0), (18797, 0, 0), (18467, 0, 0), (17994, 0, 0),
  (18755, 0, 0), (18735, 0, 0), (18859, 0, 0), (18529, 0, 0), (18427, 0, 0), (19085, 0, 0), (18509,
  0, 0)]

theorem chunk2553 : resEqT (outerT3 2 1 1 10 892685557 892642393043765439 892644949076942819
  20609744938 20609744975 gs2553)
    893101995 893061166974331308 893063723420435940 20610211332 20610211367 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
