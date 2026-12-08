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

/-- Prime counts and logarithm checkpoints from `763509759` through `763918049`. -/
def gs2239 : List (ℕ × ℕ × ℕ) := [(18695, 20453460947, 20453460952), (18470, 0, 0), (18900, 0, 0),
  (18327, 0, 0), (18081, 0, 0), (18143, 0, 0), (17898, 0, 0), (17549, 0, 0), (17837, 0, 0), (17877,
  0, 0), (17427, 0, 0), (17529, 0, 0), (17407, 0, 0), (17141, 0, 0), (17672, 0, 0), (17714, 0, 0),
  (17264, 0, 0), (17775, 0, 0), (17877, 0, 0), (17693, 0, 0), (17796, 0, 0), (17018, 0, 0), (16200,
  0, 0)]

theorem chunk2239 : resEqT (outerT3 2 1 1 10 763509759 763473190843821169 763475567151481748
  20453436446 20453436482 gs2239)
    763918049 763879360260435495 763881737030493411 20453971054 20453971095 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
