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

/-- Prime counts and logarithm checkpoints from `802226053` through `802632603`. -/
def gs2334 : List (ℕ × ℕ × ℕ) := [(28023, 20502935916, 20502935921), (27776, 0, 0), (29270, 0, 0),
  (27763, 0, 0), (27618, 0, 0), (27291, 0, 0), (27331, 0, 0), (27434, 0, 0), (27414, 0, 0), (26532,
  0, 0), (26430, 0, 0), (26060, 0, 0), (25958, 0, 0), (25856, 0, 0), (25794, 0, 0)]

theorem chunk2334 : resEqT (outerT3 2 1 1 10 802226053 802197865279717013 802200286984273028
  20502900970 20502901005 gs2334)
    802632603 802601715576365081 802604137947282220 20503407619 20503407654 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
