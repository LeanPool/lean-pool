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

/-- Prime counts and logarithm checkpoints from `927598463` through `928017637`. -/
def gs2638 : List (ℕ × ℕ × ℕ) := [(27029, 20648138642, 20648138647), (26947, 0, 0), (26348, 0, 0),
  (27194, 0, 0), (26390, 0, 0), (26761, 0, 0), (26533, 0, 0), (25936, 0, 0), (25522, 0, 0), (25254,
  0, 0), (25893, 0, 0), (26411, 0, 0), (25398, 0, 0), (25729, 0, 0), (25543, 0, 0), (26286, 0, 0)]

theorem chunk2638 : resEqT (outerT3 2 1 1 10 927598463 927564579752360429 927567176122966029
  20648109490 20648109521 gs2638)
    928017637 927982543077519448 927985140020222929 20648561280 20648561313 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
