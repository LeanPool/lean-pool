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

/-- Prime counts and logarithm checkpoints from `799324878` through `799749141`. -/
def gs2327 : List (ℕ × ℕ × ℕ) := [(28084, 20499313158, 20499313163), (28544, 0, 0), (28397, 0, 0),
  (28044, 0, 0), (26691, 0, 0), (27347, 0, 0), (26241, 0, 0), (25809, 0, 0), (25749, 0, 0), (25625,
  0, 0), (25625, 0, 0), (25462, 0, 0), (25072, 0, 0), (25666, 0, 0), (26056, 0, 0), (25851, 0, 0)]

theorem chunk2327 : resEqT (outerT3 2 1 1 10 799324878 799297844495943800 799300261488873577
  20499278008 20499278045 gs2327)
    799749141 799717961820507348 799720379494441070 20499808644 20499808679 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
