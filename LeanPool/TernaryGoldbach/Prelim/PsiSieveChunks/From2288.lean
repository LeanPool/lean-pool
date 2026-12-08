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

/-- Prime counts and logarithm checkpoints from `783259562` through `783672417`. -/
def gs2288 : List (ℕ × ℕ × ℕ) := [(17571, 20478997126, 20478997131), (17797, 0, 0), (17900, 0, 0),
  (17735, 0, 0), (17224, 0, 0), (18145, 0, 0), (18227, 0, 0), (18042, 0, 0), (18248, 0, 0), (18186,
  0, 0), (18473, 0, 0), (19026, 0, 0), (18186, 0, 0), (17510, 0, 0), (16999, 0, 0), (17817, 0, 0),
  (17429, 0, 0), (17633, 0, 0), (18002, 0, 0), (17757, 0, 0), (17715, 0, 0), (18432, 0, 0), (18801,
  0, 0)]

theorem chunk2288 : resEqT (outerT3 2 1 1 10 783259562 783221160338207596 783223554422658061
  20478974677 20478974713 gs2288)
    783672417 783635065992702499 783637460540832777 20479501637 20479501674 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
