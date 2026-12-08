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

/-- Prime counts and logarithm checkpoints from `810860050` through `811275196`. -/
def gs2355 : List (ℕ × ℕ × ℕ) := [(23606, 20513635142, 20513635147), (22800, 0, 0), (23434, 0, 0),
  (22938, 0, 0), (22394, 0, 0), (23184, 0, 0), (23362, 0, 0), (22862, 0, 0), (23832, 0, 0), (23454,
  0, 0), (23350, 0, 0), (22982, 0, 0), (23038, 0, 0), (22890, 0, 0), (22374, 0, 0), (22776, 0, 0),
  (22802, 0, 0), (23068, 0, 0)]

theorem chunk2355 : resEqT (outerT3 2 1 1 10 810860050 810836698615647678 810839133760324350
  20513606015 20513606051 gs2355)
    811275196 811252534815344977 811254970536920417 20514117867 20514117902 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
