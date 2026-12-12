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

/-- Prime counts and logarithm checkpoints from `913076081` through `913499764`. -/
def gs2603 : List (ℕ × ℕ × ℕ) := [(29093, 20632361625, 20632361630), (28907, 0, 0), (28123, 0, 0),
  (27483, 0, 0), (28040, 0, 0), (27050, 0, 0), (26019, 0, 0), (26493, 0, 0), (26245, 0, 0), (25957,
  0, 0), (25792, 0, 0), (25275, 0, 0), (25276, 0, 0), (25173, 0, 0), (24657, 0, 0), (24100, 0, 0)]

theorem chunk2603 : resEqT (outerT3 2 1 1 10 913076081 913044740096288942 913047314794304787
  20632329751 20632329782 gs2603)
    913499764 913463787138077127 913466362426937712 20632793659 20632793690 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
