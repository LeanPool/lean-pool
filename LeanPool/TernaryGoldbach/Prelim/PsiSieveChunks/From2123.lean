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

/-- Prime counts and logarithm checkpoints from `715728421` through `716143007`. -/
def gs2123 : List (ℕ × ℕ × ℕ) := [(26425, 20388848270, 20388848275), (26221, 0, 0), (26628, 0, 0),
  (26589, 0, 0), (26690, 0, 0), (26445, 0, 0), (25834, 0, 0), (26221, 0, 0), (25691, 0, 0), (25794,
  0, 0), (25059, 0, 0), (25426, 0, 0), (25834, 0, 0), (25325, 0, 0), (25304, 0, 0), (25100, 0, 0)]

theorem chunk2123 : resEqT (outerT3 2 1 1 10 715728421 715701339906434134 715703645789740376
  20388811333 20388811372 gs2123)
    716143007 716114361550493685 716116668167694279 20389390415 20389390456 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
