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

/-- Prime counts and logarithm checkpoints from `207292332` through `207696857`. -/
def gs872 : List (ℕ × ℕ × ℕ) := [(12123, 19149699065, 19149699070), (11701, 0, 0), (11471, 0, 0),
  (12180, 0, 0), (12161, 0, 0), (12047, 0, 0), (12084, 0, 0), (11836, 0, 0), (11835, 0, 0), (12276,
  0, 0), (12104, 0, 0), (12027, 0, 0), (12870, 0, 0), (13119, 0, 0), (12640, 0, 0), (12889, 0, 0),
  (12851, 0, 0), (13349, 0, 0), (13119, 0, 0), (12621, 0, 0), (13043, 0, 0), (13081, 0, 0), (12851,
  0, 0), (12870, 0, 0), (13100, 0, 0), (13139, 0, 0), (12909, 0, 0), (13196, 0, 0), (12736, 0, 0),
  (13330, 0, 0), (13254, 0, 0), (13713, 0, 0)]

theorem chunk872 : resEqT (outerT3 2 1 1 10 207292332 207275659849765004 207276932066697167
  19149640513 19149640662 gs872)
    207696857 207681805485092707 207683078997916206 19151590080 19151590231 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
