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

/-- Prime counts and logarithm checkpoints from `996183762` through `996604736`. -/
def gs2804 : List (ℕ × ℕ × ℕ) := [(30293, 20719472705, 20719472710), (29257, 0, 0), (29339, 0, 0),
  (29630, 0, 0), (29858, 0, 0), (29588, 0, 0), (30231, 0, 0), (30335, 0, 0), (30376, 0, 0), (29733,
  0, 0), (30770, 0, 0), (29837, 0, 0), (30708, 0, 0), (31019, 0, 0)]

theorem chunk2804 : resEqT (outerT3 2 1 1 10 996183762 996150930432338054 996153612791023394
  20719442283 20719442312 gs2804)
    996604736 996572285008239229 996574967981058635 20719864780 20719864810 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
