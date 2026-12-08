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

/-- Prime counts and logarithm checkpoints from `716543943` through `716963589`. -/
def gs2125 : List (ℕ × ℕ × ℕ) := [(25488, 20389985701, 20389985706), (25713, 0, 0), (25325, 0, 0),
  (24612, 0, 0), (24387, 0, 0), (24204, 0, 0), (23552, 0, 0), (24285, 0, 0), (24449, 0, 0), (24530,
  0, 0), (24307, 0, 0), (24510, 0, 0), (24530, 0, 0), (24836, 0, 0), (25510, 0, 0), (24836, 0, 0),
  (24572, 0, 0)]

theorem chunk2125 : resEqT (outerT3 2 1 1 10 716543943 716515894985965968 716518202292567583
  20389950113 20389950154 gs2125)
    716963589 716935688976956665 716937996993272225 20390535595 20390535634 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
