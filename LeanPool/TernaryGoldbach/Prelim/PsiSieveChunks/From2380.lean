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

/-- Prime counts and logarithm checkpoints from `821231820` through `821641102`. -/
def gs2380 : List (ℕ × ℕ × ℕ) := [(24816, 20526346206, 20526346211), (24622, 0, 0), (24678, 0, 0),
  (25380, 0, 0), (25992, 0, 0), (25164, 0, 0), (25938, 0, 0), (25022, 0, 0), (25980, 0, 0), (25816,
  0, 0), (25778, 0, 0), (25630, 0, 0), (26010, 0, 0), (26244, 0, 0), (26478, 0, 0), (25734, 0, 0)]

theorem chunk2380 : resEqT (outerT3 2 1 1 10 821231820 821207856053543190 821210307261559526
  20526315973 20526316008 gs2380)
    821641102 821615780184916225 821618232012369661 20526814226 20526814261 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
