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

/-- Prime counts and logarithm checkpoints from `809620962` through `810021826`. -/
def gs2352 : List (ℕ × ℕ × ℕ) := [(24078, 20512106485, 20512106490), (24328, 0, 0), (25170, 0, 0),
  (25224, 0, 0), (24950, 0, 0), (24834, 0, 0), (24846, 0, 0), (25284, 0, 0), (25230, 0, 0), (25422,
  0, 0), (24798, 0, 0), (24990, 0, 0), (25302, 0, 0), (25252, 0, 0), (25352, 0, 0), (25804, 0, 0)]

theorem chunk2352 : resEqT (outerT3 2 1 1 10 809620962 809597539217995321 809599972512020462
  20512076729 20512076765 gs2352)
    810021826 809996421579177313 809998855475338430 20512571732 20512571767 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
