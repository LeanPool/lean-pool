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

/-- Prime counts and logarithm checkpoints from `963428301` through `963845886`. -/
def gs2725 : List (ℕ × ℕ × ℕ) := [(29478, 20686039222, 20686039227), (29231, 0, 0), (29602, 0, 0),
  (29727, 0, 0), (29893, 0, 0), (30057, 0, 0), (29521, 0, 0), (30078, 0, 0), (29438, 0, 0), (29396,
  0, 0), (29892, 0, 0), (30328, 0, 0), (30099, 0, 0), (30845, 0, 0)]

theorem chunk2725 : resEqT (outerT3 2 1 1 10 963428301 963395701583049420 963398339585331293
  20686008613 20686008644 gs2725)
    963845886 963815135184151260 963817773814501617 20686441956 20686441985 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
