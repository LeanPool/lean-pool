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

/-- Prime counts and logarithm checkpoints from `969668632` through `970090465`. -/
def gs2740 : List (ℕ × ℕ × ℕ) := [(30646, 20692496556, 20692496561), (30378, 0, 0), (30212, 0, 0),
  (29777, 0, 0), (30481, 0, 0), (30192, 0, 0), (29757, 0, 0), (30212, 0, 0), (30440, 0, 0), (30502,
  0, 0), (30274, 0, 0), (29468, 0, 0), (29654, 0, 0), (29840, 0, 0)]

theorem chunk2740 : resEqT (outerT3 2 1 1 10 969668632 969636999627916403 969639646753647865
  20692464939 20692464970 gs2740)
    970090465 970058136788657633 970060784547054603 20692899875 20692899905 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
