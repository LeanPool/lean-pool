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

/-- Prime counts and logarithm checkpoints from `964245928` through `964646946`. -/
def gs2727 : List (ℕ × ℕ × ℕ) := [(30810, 20686888881, 20686888886), (30524, 0, 0), (30658, 0, 0),
  (31410, 0, 0), (31163, 0, 0), (30721, 0, 0), (31093, 0, 0), (30991, 0, 0), (30928, 0, 0), (31156,
  0, 0), (30514, 0, 0), (30411, 0, 0), (30639, 0, 0)]

theorem chunk2727 : resEqT (outerT3 2 1 1 10 964245928 964215442224246058 964218081472697040
  20686856917 20686856946 gs2727)
    964646946 964615984869101980 964618624737170029 20687272717 20687272746 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
