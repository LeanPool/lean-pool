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

/-- Prime counts and logarithm checkpoints from `925120031` through `925546976`. -/
def gs2632 : List (ℕ × ℕ × ℕ) := [(28306, 20645464644, 20645464649), (29111, 0, 0), (28925, 0, 0),
  (29008, 0, 0), (29153, 0, 0), (28760, 0, 0), (28657, 0, 0), (28471, 0, 0), (28162, 0, 0), (29049,
  0, 0), (28802, 0, 0), (28409, 0, 0), (27749, 0, 0), (27088, 0, 0), (27295, 0, 0)]

theorem chunk2632 : resEqT (outerT3 2 1 1 10 925120031 925087505975765521 925090098564997792
  20645434032 20645434065 gs2632)
    925546976 925512620519136156 925515213742443149 20645895429 20645895461 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
