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

/-- Prime counts and logarithm checkpoints from `716963589` through `717375742`. -/
def gs2126 : List (ℕ × ℕ × ℕ) := [(25652, 20390571390, 20390571395), (25754, 0, 0), (25836, 0, 0),
  (26040, 0, 0), (25836, 0, 0), (25509, 0, 0), (25795, 0, 0), (25714, 0, 0), (25592, 0, 0), (25693,
  0, 0), (25693, 0, 0), (25755, 0, 0), (25327, 0, 0), (25856, 0, 0), (26142, 0, 0), (25959, 0, 0)]

theorem chunk2126 : resEqT (outerT3 2 1 1 10 716963589 716935688976956665 716937996993272225
  20390535595 20390535634 gs2126)
    717375742 717348154182097600 717350462925430762 20391110288 20391110328 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
