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

/-- Prime counts and logarithm checkpoints from `789410147` through `789817258`. -/
def gs2303 : List (ℕ × ℕ × ℕ) := [(22761, 20486825405, 20486825410), (22926, 0, 0), (22413, 0, 0),
  (22045, 0, 0), (22413, 0, 0), (22455, 0, 0), (22044, 0, 0), (22045, 0, 0), (21861, 0, 0), (21840,
  0, 0), (22311, 0, 0), (22372, 0, 0), (22967, 0, 0), (22988, 0, 0), (23192, 0, 0), (23377, 0, 0),
  (23807, 0, 0), (23294, 0, 0)]

theorem chunk2303 : resEqT (outerT3 2 1 1 10 789410147 789376715835406890 789379117536874571
  20486796555 20486796595 gs2303)
    789817258 789784838175677907 789787240448478987 20487312140 20487312176 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
