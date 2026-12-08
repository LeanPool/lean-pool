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

/-- Prime counts and logarithm checkpoints from `819571420` through `819982996`. -/
def gs2376 : List (ℕ × ℕ × ℕ) := [(25740, 20524323507, 20524323512), (25976, 0, 0), (25956, 0, 0),
  (25740, 0, 0), (24798, 0, 0), (25056, 0, 0), (24832, 0, 0), (25158, 0, 0), (25712, 0, 0), (26148,
  0, 0), (26164, 0, 0), (26306, 0, 0), (26316, 0, 0), (26214, 0, 0), (25402, 0, 0), (26058, 0, 0)]

theorem chunk2376 : resEqT (outerT3 2 1 1 10 819571420 819546087570262522 819548536251506680
  20524292085 20524292120 gs2376)
    819982996 819957337522427478 819959786832960698 20524794144 20524794179 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
