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

/-- Prime counts and logarithm checkpoints from `900843247` through `901245806`. -/
def gs2573 : List (ℕ × ℕ × ℕ) := [(15279, 20618858782, 20618858787), (15321, 0, 0), (14969, 0, 0),
  (15279, 0, 0), (15300, 0, 0), (14620, 0, 0), (14969, 0, 0), (15651, 0, 0), (15712, 0, 0), (16001,
  0, 0), (16124, 0, 0), (16970, 0, 0), (17135, 0, 0), (16682, 0, 0), (16846, 0, 0), (17238, 0, 0),
  (16743, 0, 0), (16702, 0, 0), (16476, 0, 0), (16599, 0, 0), (16599, 0, 0), (16475, 0, 0), (16372,
  0, 0), (16084, 0, 0), (16413, 0, 0)]

theorem chunk2573 : resEqT (outerT3 2 1 1 10 900843247 900798498689634320 900801062064165759
  20618841806 20618841841 gs2573)
    901245806 901202178566420661 901204742291860093 20619288575 20619288610 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
