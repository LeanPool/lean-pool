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

/-- Prime counts and logarithm checkpoints from `930498655` through `930912481`. -/
def gs2645 : List (ℕ × ℕ × ℕ) := [(21953, 20651254779, 20651254784), (21788, 0, 0), (21994, 0, 0),
  (21602, 0, 0), (21354, 0, 0), (21746, 0, 0), (22119, 0, 0), (22345, 0, 0), (21313, 0, 0), (21107,
  0, 0), (21726, 0, 0), (22118, 0, 0), (21706, 0, 0), (21251, 0, 0), (21561, 0, 0), (22159, 0, 0),
  (22387, 0, 0), (21727, 0, 0), (21870, 0, 0)]

theorem chunk2645 : resEqT (outerT3 2 1 1 10 930498655 930459600080328423 930462199994723094
  20651231171 20651231206 gs2645)
    930912481 930873661494851699 930876261878817277 20651675812 20651675840 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
