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

/-- Prime counts and logarithm checkpoints from `928850644` through `929256898`. -/
def gs2641 : List (ℕ × ℕ × ℕ) := [(25585, 20649486055, 20649486060), (24533, 0, 0), (24078, 0, 0),
  (23954, 0, 0), (24512, 0, 0), (23706, 0, 0), (23831, 0, 0), (23169, 0, 0), (22964, 0, 0), (22798,
  0, 0), (22550, 0, 0), (21538, 0, 0), (20898, 0, 0), (20486, 0, 0), (20134, 0, 0), (20568, 0, 0),
  (20279, 0, 0), (20671, 0, 0)]

theorem chunk2641 : resEqT (outerT3 2 1 1 10 928850644 928815275771556741 928817873845935598
  20649458499 20649458532 gs2641)
    929256898 929216230324298356 929218828873159102 20649895774 20649895805 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
