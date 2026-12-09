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

/-- Prime counts and logarithm checkpoints from `900442017` through `900843247`. -/
def gs2572 : List (ℕ × ℕ × ℕ) := [(13567, 20618411395, 20618411400), (13815, 0, 0), (14454, 0, 0),
  (14557, 0, 0), (14990, 0, 0), (15485, 0, 0), (14928, 0, 0), (14929, 0, 0), (15052, 0, 0), (15072,
  0, 0), (14681, 0, 0), (14269, 0, 0), (15010, 0, 0), (14826, 0, 0), (15258, 0, 0), (15217, 0, 0),
  (15794, 0, 0), (15403, 0, 0), (14681, 0, 0), (14475, 0, 0), (14805, 0, 0), (14701, 0, 0), (14867,
  0, 0), (14640, 0, 0), (15031, 0, 0), (15156, 0, 0), (15567, 0, 0)]

theorem chunk2572 : resEqT (outerT3 2 1 1 10 900442017 900395569807237914 900398132858738776
  20618396309 20618396350 gs2572)
    900843247 900798498689634320 900801062064165759 20618841806 20618841841 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
