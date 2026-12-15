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

/-- Prime counts and logarithm checkpoints from `706296532` through `706698240`. -/
def gs2100 : List (ℕ × ℕ × ℕ) := [(24338, 20375580180, 20375580185), (23778, 0, 0), (23938, 0, 0),
  (24102, 0, 0), (23940, 0, 0), (24104, 0, 0), (24594, 0, 0), (24186, 0, 0), (24208, 0, 0), (23258,
  0, 0), (22834, 0, 0), (22974, 0, 0), (22212, 0, 0), (22350, 0, 0), (23390, 0, 0), (23832, 0, 0),
  (23670, 0, 0)]

theorem chunk2100 : resEqT (outerT3 2 1 1 10 706296532 706272750715436291 706275041525805762
  20375545704 20375545743 gs2100)
    706698240 706674928511575598 706677219982937203 20376114297 20376114334 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
