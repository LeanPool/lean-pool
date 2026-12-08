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

/-- Prime counts and logarithm checkpoints from `206885148` through `207292332`. -/
def gs871 : List (ℕ × ℕ × ℕ) := [(11776, 19147731273, 19147731278), (11279, 0, 0), (11662, 0, 0),
  (11451, 0, 0), (11432, 0, 0), (12236, 0, 0), (12447, 0, 0), (12275, 0, 0), (11949, 0, 0), (12333,
  0, 0), (12294, 0, 0), (12083, 0, 0), (11815, 0, 0), (11663, 0, 0), (11489, 0, 0), (11280, 0, 0),
  (11375, 0, 0), (11413, 0, 0), (11816, 0, 0), (11662, 0, 0), (11950, 0, 0), (11700, 0, 0), (11625,
  0, 0), (11432, 0, 0), (10993, 0, 0), (11107, 0, 0), (10533, 0, 0), (10992, 0, 0), (10609, 0, 0),
  (11203, 0, 0), (11261, 0, 0), (11605, 0, 0), (11931, 0, 0), (12123, 0, 0), (12390, 0, 0)]

theorem chunk871 : resEqT (outerT3 2 1 1 10 206885148 206868157832879215 206869428851043327
  19147674286 19147674429 gs871)
    207292332 207275659849765004 207276932066697167 19149640513 19149640662 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
