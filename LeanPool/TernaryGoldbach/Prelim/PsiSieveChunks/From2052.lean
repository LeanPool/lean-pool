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

/-- Prime counts and logarithm checkpoints from `686491241` through `686910575`. -/
def gs2052 : List (ℕ × ℕ × ℕ) := [(23909, 20347138849, 20347138854), (23400, 0, 0), (24254, 0, 0),
  (24438, 0, 0), (24865, 0, 0), (24560, 0, 0), (24276, 0, 0), (24275, 0, 0), (24438, 0, 0), (24459,
  0, 0), (24539, 0, 0), (25375, 0, 0), (24947, 0, 0), (25089, 0, 0), (25497, 0, 0), (25801, 0, 0),
  (25212, 0, 0)]

theorem chunk2052 : resEqT (outerT3 2 1 1 10 686491241 686462748069246378 686465005919318798
  20347104005 20347104043 gs2052)
    686910575 686883389687235711 686885648280649682 20347714655 20347714693 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
