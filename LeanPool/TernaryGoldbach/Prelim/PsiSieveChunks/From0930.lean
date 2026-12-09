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

/-- Prime counts and logarithm checkpoints from `229808426` through `230219016`. -/
def gs930 : List (ℕ × ℕ × ℕ) := [(10243, 19252801158, 19252801163), (10089, 0, 0), (9877, 0, 0),
  (9531, 0, 0), (9358, 0, 0), (9473, 0, 0), (9030, 0, 0), (9358, 0, 0), (9068, 0, 0), (8780, 0, 0),
  (8973, 0, 0), (8876, 0, 0), (9242, 0, 0), (9358, 0, 0), (9839, 0, 0), (9859, 0, 0), (10281, 0, 0),
  (10321, 0, 0), (10436, 0, 0), (10359, 0, 0), (10667, 0, 0), (11033, 0, 0), (11053, 0, 0), (11418,
  0, 0), (11264, 0, 0), (11129, 0, 0), (10668, 0, 0), (10571, 0, 0), (10821, 0, 0), (11342, 0, 0),
  (11341, 0, 0), (11091, 0, 0), (11033, 0, 0), (11014, 0, 0), (10822, 0, 0), (10706, 0, 0), (10475,
  0, 0), (10572, 0, 0), (10436, 0, 0), (10783, 0, 0)]

theorem chunk930 : resEqT (outerT3 2 1 1 10 229808426 229788350601896729 229789682095282806
  19252756535 19252756643 gs930)
    230219016 230199203752299989 230200536204490084 19254541592 19254541718 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
