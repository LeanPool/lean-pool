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

/-- Prime counts and logarithm checkpoints from `810442656` through `810860050`. -/
def gs2354 : List (ℕ × ℕ × ℕ) := [(23830, 20513120546, 20513120551), (23964, 0, 0), (24392, 0, 0),
  (25116, 0, 0), (24234, 0, 0), (25284, 0, 0), (24174, 0, 0), (24678, 0, 0), (24948, 0, 0), (25414,
  0, 0), (25190, 0, 0), (25060, 0, 0), (24800, 0, 0), (24438, 0, 0), (24438, 0, 0), (23686, 0, 0),
  (23748, 0, 0)]

theorem chunk2354 : resEqT (outerT3 2 1 1 10 810442656 810419477904202265 810421912432284997
  20513091128 20513091163 gs2354)
    810860050 810836698615647678 810839133760324350 20513606015 20513606051 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
