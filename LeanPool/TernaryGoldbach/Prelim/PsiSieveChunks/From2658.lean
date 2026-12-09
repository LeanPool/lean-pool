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

/-- Prime counts and logarithm checkpoints from `935849761` through `936257587`. -/
def gs2658 : List (ℕ × ℕ × ℕ) := [(27784, 20656995195, 20656995200), (28095, 0, 0), (27330, 0, 0),
  (27082, 0, 0), (27929, 0, 0), (27310, 0, 0), (26979, 0, 0), (26111, 0, 0), (25988, 0, 0), (27041,
  0, 0), (28198, 0, 0), (28095, 0, 0), (27062, 0, 0), (26463, 0, 0), (26359, 0, 0)]

theorem chunk2658 : resEqT (outerT3 2 1 1 10 935849761 935816362407467218 935818968716409611
  20656965494 20656965526 gs2658)
    936257587 936223267322436832 936225874204056691 20657401182 20657401211 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
