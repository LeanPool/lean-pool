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

/-- Prime counts and logarithm checkpoints from `683217557` through `683620925`. -/
def gs2044 : List (ℕ × ℕ × ℕ) := [(17312, 20342349234, 20342349239), (17047, 0, 0), (17394, 0, 0),
  (17129, 0, 0), (17169, 0, 0), (17678, 0, 0), (17638, 0, 0), (17190, 0, 0), (17272, 0, 0), (16783,
  0, 0), (16783, 0, 0), (17170, 0, 0), (18492, 0, 0), (17658, 0, 0), (17495, 0, 0), (17618, 0, 0),
  (17658, 0, 0), (17394, 0, 0), (18024, 0, 0), (18635, 0, 0), (18329, 0, 0), (17781, 0, 0), (17719,
  0, 0)]

theorem chunk2044 : resEqT (outerT3 2 1 1 10 683217557 683182592397443974 683184845342750543
  20342323878 20342323920 gs2044)
    683620925 683586535529884296 683588788985416536 20342914100 20342914139 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
