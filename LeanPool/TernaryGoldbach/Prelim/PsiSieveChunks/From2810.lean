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

/-- Prime counts and logarithm checkpoints from `998676592` through `999088900`. -/
def gs2810 : List (ℕ × ℕ × ℕ) := [(27398, 20721968984, 20721968989), (27430, 0, 0), (27126, 0, 0),
  (27440, 0, 0), (27700, 0, 0), (27710, 0, 0), (27772, 0, 0), (27162, 0, 0), (27752, 0, 0), (27658,
  0, 0), (26900, 0, 0), (26820, 0, 0), (27762, 0, 0), (27820, 0, 0), (27858, 0, 0)]

theorem chunk2810 : resEqT (outerT3 2 1 1 10 998676592 998649492057598517 998652178096086139
  20721941537 20721941567 gs2810)
    999088900 999061510247057972 999064196833045160 20722354307 20722354336 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
