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

/-- Prime counts and logarithm checkpoints from `972642696` through `973050000`. -/
def gs2747 : List (ℕ × ℕ × ℕ) := [(29637, 20695557821, 20695557826), (30299, 0, 0), (29244, 0, 0),
  (29740, 0, 0), (29555, 0, 0), (29658, 0, 0), (29554, 0, 0), (29078, 0, 0), (28810, 0, 0), (28209,
  0, 0), (28520, 0, 0), (28561, 0, 0), (28271, 0, 0), (28168, 0, 0)]

theorem chunk2747 : resEqT (outerT3 2 1 1 10 972642696 972609958973726023 972612610592497380
  20695527338 20695527368 gs2747)
    973050000 973016091816929739 973018744023138151 20695946010 20695946040 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
