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

/-- Prime counts and logarithm checkpoints from `761041651` through `761452372`. -/
def gs2233 : List (ℕ × ℕ × ℕ) := [(16238, 20450219980, 20450219985), (16749, 0, 0), (16688, 0, 0),
  (16463, 0, 0), (16647, 0, 0), (16320, 0, 0), (16013, 0, 0), (15891, 0, 0), (15706, 0, 0), (15625,
  0, 0), (15706, 0, 0), (15829, 0, 0), (15012, 0, 0), (15686, 0, 0), (15808, 0, 0), (14930, 0, 0),
  (15072, 0, 0), (15032, 0, 0), (14950, 0, 0), (15379, 0, 0), (15543, 0, 0), (15421, 0, 0), (15706,
  0, 0), (15891, 0, 0), (16218, 0, 0), (16198, 0, 0)]

theorem chunk2233 : resEqT (outerT3 2 1 1 10 761041651 761002715097890494 761005088455811875
  20450198630 20450198667 gs2233)
    761452372 761413094446467725 761415468221623472 20450738163 20450738202 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
