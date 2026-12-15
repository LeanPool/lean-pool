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

/-- Prime counts and logarithm checkpoints from `974690705` through `975101197`. -/
def gs2752 : List (ℕ × ℕ × ℕ) := [(26431, 20697657867, 20697657872), (26660, 0, 0), (27115, 0, 0),
  (27404, 0, 0), (26867, 0, 0), (27322, 0, 0), (26742, 0, 0), (27239, 0, 0), (28357, 0, 0), (28150,
  0, 0), (28005, 0, 0), (28047, 0, 0), (27964, 0, 0), (27094, 0, 0), (27095, 0, 0)]

theorem chunk2752 : resEqT (outerT3 2 1 1 10 974690705 974654696860513032 974657351292861144
  20697630736 20697630769 gs2752)
    975101197 975065859186100830 975068514176566469 20698051799 20698051829 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
