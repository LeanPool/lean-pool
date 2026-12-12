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

/-- Prime counts and logarithm checkpoints from `819982996` through `820407646`. -/
def gs2377 : List (ℕ × ℕ × ℕ) := [(26574, 20524826566, 20524826571), (27068, 0, 0), (26610, 0, 0),
  (26572, 0, 0), (26666, 0, 0), (26976, 0, 0), (26868, 0, 0), (26520, 0, 0), (26716, 0, 0), (26504,
  0, 0), (25848, 0, 0), (25138, 0, 0), (26130, 0, 0), (26352, 0, 0), (26310, 0, 0), (27798, 0, 0)]

theorem chunk2377 : resEqT (outerT3 2 1 1 10 819982996 819957337522427478 819959786832960698
  20524794144 20524794179 gs2377)
    820407646 820380255895983923 820382705873780864 20525311886 20525311921 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
