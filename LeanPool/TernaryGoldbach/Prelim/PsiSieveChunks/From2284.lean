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

/-- Prime counts and logarithm checkpoints from `781625879` through `782032057`. -/
def gs2284 : List (ℕ × ℕ × ℕ) := [(16362, 20476907699, 20476907704), (16259, 0, 0), (15645, 0, 0),
  (16095, 0, 0), (15440, 0, 0), (15092, 0, 0), (14273, 0, 0), (14089, 0, 0), (14396, 0, 0), (14273,
  0, 0), (14539, 0, 0), (14908, 0, 0), (14928, 0, 0), (14663, 0, 0), (14047, 0, 0), (14007, 0, 0),
  (14621, 0, 0), (14335, 0, 0), (14887, 0, 0), (15236, 0, 0), (15502, 0, 0), (15358, 0, 0), (15297,
  0, 0), (15523, 0, 0), (15850, 0, 0), (15358, 0, 0), (15195, 0, 0)]

theorem chunk2284 : resEqT (outerT3 2 1 1 10 781625879 781586325893830533 781588718353388248
  20476886748 20476886791 gs2284)
    782032057 781991322726050286 781993715567231601 20477406271 20477406314 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
