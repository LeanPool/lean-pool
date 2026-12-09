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

/-- Prime counts and logarithm checkpoints from `879569655` through `879987441`. -/
def gs2521 : List (ℕ × ℕ × ℕ) := [(24962, 20594971694, 20594971699), (25271, 0, 0), (25456, 0, 0),
  (25847, 0, 0), (26178, 0, 0), (26156, 0, 0), (25951, 0, 0), (25765, 0, 0), (26342, 0, 0), (26178,
  0, 0), (26630, 0, 0), (26631, 0, 0), (26836, 0, 0), (26466, 0, 0), (26692, 0, 0), (26425, 0, 0)]

theorem chunk2521 : resEqT (outerT3 2 1 1 10 879569655 879535302132944636 879537842961765102
  20594943303 20594943334 gs2521)
    879987441 879954351960996900 879956893394267899 20595418176 20595418210 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
