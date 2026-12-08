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

/-- Prime counts and logarithm checkpoints from `747174874` through `747576970`. -/
def gs2199 : List (ℕ × ℕ × ℕ) := [(20085, 20431836696, 20431836701), (20207, 0, 0), (19841, 0, 0),
  (19962, 0, 0), (20045, 0, 0), (20473, 0, 0), (20228, 0, 0), (20781, 0, 0), (19819, 0, 0), (19391,
  0, 0), (19554, 0, 0), (19759, 0, 0), (19513, 0, 0), (19677, 0, 0), (19861, 0, 0), (20535, 0, 0),
  (20821, 0, 0), (20780, 0, 0), (20025, 0, 0), (20739, 0, 0)]

theorem chunk2199 : resEqT (outerT3 2 1 1 10 747174874 747140290179245903 747142647452261472
  20431809798 20431809836 gs2199)
    747576970 747542720142630837 747545077946038722 20432347808 20432347848 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
