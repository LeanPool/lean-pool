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

/-- Prime counts and logarithm checkpoints from `824127726` through `824537998`. -/
def gs2387 : List (ℕ × ℕ × ℕ) := [(26094, 20529867743, 20529867748), (25750, 0, 0), (26258, 0, 0),
  (26988, 0, 0), (26634, 0, 0), (27316, 0, 0), (27312, 0, 0), (27704, 0, 0), (28458, 0, 0), (28020,
  0, 0), (28162, 0, 0), (27936, 0, 0), (28002, 0, 0), (27786, 0, 0), (27852, 0, 0)]

theorem chunk2387 : resEqT (outerT3 2 1 1 10 824127726 824102456580472738 824104912310754389
  20529836066 20529836101 gs2387)
    824537998 824510553292018140 824513009682824736 20530333769 20530333805 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
