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

/-- Prime counts and logarithm checkpoints from `843231666` through `843633586`. -/
def gs2433 : List (ℕ × ℕ × ℕ) := [(22840, 20552779373, 20552779378), (22124, 0, 0), (21700, 0, 0),
  (21558, 0, 0), (21798, 0, 0), (21816, 0, 0), (21278, 0, 0), (20742, 0, 0), (20778, 0, 0), (20662,
  0, 0), (20748, 0, 0), (20336, 0, 0), (21052, 0, 0), (21042, 0, 0), (20582, 0, 0), (20946, 0, 0),
  (20874, 0, 0), (20658, 0, 0), (20386, 0, 0)]

theorem chunk2433 : resEqT (outerT3 2 1 1 10 843231666 843209667289478153 843212153504364887
  20552752270 20552752307 gs2433)
    843633586 843613615515458667 843616102224009461 20553228804 20553228833 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
