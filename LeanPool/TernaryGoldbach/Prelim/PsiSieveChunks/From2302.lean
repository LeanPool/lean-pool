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

/-- Prime counts and logarithm checkpoints from `788992802` through `789410147`. -/
def gs2302 : List (ℕ × ℕ × ℕ) := [(20794, 20486294108, 20486294113), (21163, 0, 0), (21368, 0, 0),
  (21040, 0, 0), (21184, 0, 0), (21060, 0, 0), (21717, 0, 0), (21614, 0, 0), (22044, 0, 0), (22331,
  0, 0), (22413, 0, 0), (22044, 0, 0), (22495, 0, 0), (22700, 0, 0), (22475, 0, 0), (22290, 0, 0),
  (23008, 0, 0), (22843, 0, 0), (22762, 0, 0)]

theorem chunk2302 : resEqT (outerT3 2 1 1 10 788992802 788957418273100997 788959819404002035
  20486267737 20486267777 gs2302)
    789410147 789376715835406890 789379117536874571 20486796555 20486796595 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
