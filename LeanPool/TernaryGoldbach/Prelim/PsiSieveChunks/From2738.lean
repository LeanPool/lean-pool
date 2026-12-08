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

/-- Prime counts and logarithm checkpoints from `968821040` through `969246021`. -/
def gs2738 : List (ℕ × ℕ × ℕ) := [(28618, 20691620004, 20691620009), (28948, 0, 0), (28059, 0, 0),
  (27293, 0, 0), (27604, 0, 0), (27645, 0, 0), (28307, 0, 0), (28907, 0, 0), (28638, 0, 0), (28618,
  0, 0), (28142, 0, 0), (28100, 0, 0), (28122, 0, 0), (28680, 0, 0), (29300, 0, 0)]

theorem chunk2738 : resEqT (outerT3 2 1 1 10 968821040 968787406265641957 968790052151123423
  20691590452 20691590481 gs2738)
    969246021 969213512419925660 969216158908029579 20692029015 20692029045 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
