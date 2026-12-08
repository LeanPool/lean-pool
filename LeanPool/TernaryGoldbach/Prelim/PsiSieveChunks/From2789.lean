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

/-- Prime counts and logarithm checkpoints from `989984384` through `990403325`. -/
def gs2789 : List (ℕ × ℕ × ℕ) := [(27260, 20713227260, 20713227265), (27280, 0, 0), (27197, 0, 0),
  (27405, 0, 0), (28605, 0, 0), (27944, 0, 0), (28046, 0, 0), (28772, 0, 0), (28316, 0, 0), (27923,
  0, 0), (27881, 0, 0), (27902, 0, 0), (28544, 0, 0), (27799, 0, 0), (28067, 0, 0)]

theorem chunk2789 : resEqT (outerT3 2 1 1 10 989984384 989948715984576945 989951389635953876
  20713199712 20713199742 gs2789)
    990403325 990367561574237264 990370235796376992 20713622802 20713622832 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
