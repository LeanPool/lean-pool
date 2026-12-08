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

/-- Prime counts and logarithm checkpoints from `683620925` through `684024935`. -/
def gs2045 : List (ℕ × ℕ × ℕ) := [(17902, 20342940303, 20342940308), (18411, 0, 0), (18859, 0, 0),
  (18737, 0, 0), (18207, 0, 0), (18432, 0, 0), (18146, 0, 0), (18229, 0, 0), (18757, 0, 0), (18248,
  0, 0), (18147, 0, 0), (17740, 0, 0), (17882, 0, 0), (17455, 0, 0), (17578, 0, 0), (18146, 0, 0),
  (18229, 0, 0), (18452, 0, 0), (18411, 0, 0), (19124, 0, 0), (19408, 0, 0), (19510, 0, 0)]

theorem chunk2045 : resEqT (outerT3 2 1 1 10 683620925 683586535529884296 683588788985416536
  20342914100 20342914139 gs2045)
    684024935 683992829860445657 683995083853240125 20343504907 20343504951 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
