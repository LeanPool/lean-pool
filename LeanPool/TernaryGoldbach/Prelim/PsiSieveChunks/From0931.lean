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

/-- Prime counts and logarithm checkpoints from `230219016` through `230624041`. -/
def gs931 : List (ℕ × ℕ × ℕ) := [(10533, 19254587406, 19254587411), (10302, 0, 0), (9994, 0, 0),
  (10109, 0, 0), (10052, 0, 0), (10109, 0, 0), (10167, 0, 0), (10533, 0, 0), (10110, 0, 0), (9878,
  0, 0), (9898, 0, 0), (10071, 0, 0), (9936, 0, 0), (9609, 0, 0), (9397, 0, 0), (9417, 0, 0), (9320,
  0, 0), (9301, 0, 0), (9474, 0, 0), (9571, 0, 0), (9378, 0, 0), (9878, 0, 0), (9802, 0, 0), (10090,
  0, 0), (9995, 0, 0), (10475, 0, 0), (10495, 0, 0), (10264, 0, 0), (9802, 0, 0), (10129, 0, 0),
  (10091, 0, 0), (9937, 0, 0), (10495, 0, 0), (10302, 0, 0), (10380, 0, 0), (11131, 0, 0), (11073,
  0, 0), (11361, 0, 0), (11324, 0, 0), (10842, 0, 0)]

theorem chunk931 : resEqT (outerT3 2 1 1 10 230219016 230199203752299989 230200536204490084
  19254541592 19254541718 gs931)
    230624041 230604761020085164 230606094401254113 19256299355 19256299475 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
