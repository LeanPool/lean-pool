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

/-- Prime counts and logarithm checkpoints from `912648468` through `913076081`. -/
def gs2602 : List (ℕ × ℕ × ℕ) := [(27895, 20631891897, 20631891902), (27895, 0, 0), (27524, 0, 0),
  (28081, 0, 0), (28040, 0, 0), (28081, 0, 0), (28184, 0, 0), (28102, 0, 0), (28432, 0, 0), (28618,
  0, 0), (28989, 0, 0), (29278, 0, 0), (29340, 0, 0), (29917, 0, 0), (29237, 0, 0)]

theorem chunk2602 : resEqT (outerT3 2 1 1 10 912648468 912615943580498979 912618517628814229
  20631861317 20631861352 gs2602)
    913076081 913044740096288942 913047314794304787 20632329751 20632329782 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
