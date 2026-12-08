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

/-- Prime counts and logarithm checkpoints from `713661832` through `714075622`. -/
def gs2118 : List (ℕ × ℕ × ℕ) := [(23108, 20385952160, 20385952165), (23062, 0, 0), (22590, 0, 0),
  (22098, 0, 0), (22860, 0, 0), (22356, 0, 0), (21506, 0, 0), (22146, 0, 0), (23304, 0, 0), (23530,
  0, 0), (23178, 0, 0), (23202, 0, 0), (23490, 0, 0), (24626, 0, 0), (23722, 0, 0), (23652, 0, 0),
  (22764, 0, 0), (22596, 0, 0)]

theorem chunk2118 : resEqT (outerT3 2 1 1 10 713661832 713639730424102519 713642032808828841
  20385919763 20385919803 gs2118)
    714075622 714053386690078760 714055689729022026 20386499407 20386499446 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
