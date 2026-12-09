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

/-- Prime counts and logarithm checkpoints from `205269960` through `205678356`. -/
def gs867 : List (ℕ × ℕ × ℕ) := [(11408, 19139892120, 19139892125), (11446, 0, 0), (11715, 0, 0),
  (11389, 0, 0), (11083, 0, 0), (11312, 0, 0), (11121, 0, 0), (11600, 0, 0), (12251, 0, 0), (11829,
  0, 0), (12059, 0, 0), (12021, 0, 0), (12175, 0, 0), (11638, 0, 0), (11696, 0, 0), (11638, 0, 0),
  (12040, 0, 0), (11964, 0, 0), (11964, 0, 0), (12155, 0, 0), (11868, 0, 0), (11869, 0, 0), (11791,
  0, 0), (11333, 0, 0), (11389, 0, 0), (11792, 0, 0), (11333, 0, 0), (11715, 0, 0), (11562, 0, 0),
  (12041, 0, 0), (12175, 0, 0), (11562, 0, 0), (11352, 0, 0), (11045, 0, 0), (11065, 0, 0)]

theorem chunk867 : resEqT (outerT3 2 1 1 10 205269960 205252713777281619 205253980189241681
  19139836475 19139836624 gs867)
    205678356 205660604220234790 205661871844639116 19141824055 19141824202 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
