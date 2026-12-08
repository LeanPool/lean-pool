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

/-- Prime counts and logarithm checkpoints from `917636642` through `918042657`. -/
def gs2614 : List (ℕ × ℕ × ℕ) := [(28996, 20637343651, 20637343656), (28811, 0, 0), (28315, 0, 0),
  (28997, 0, 0), (27655, 0, 0), (27036, 0, 0), (26974, 0, 0), (26705, 0, 0), (27140, 0, 0), (26644,
  0, 0), (26272, 0, 0), (26128, 0, 0), (25943, 0, 0), (25199, 0, 0), (25200, 0, 0)]

theorem chunk2614 : resEqT (outerT3 2 1 1 10 917636642 917605053524246389 917607634928255280
  20637312040 20637312071 gs2614)
    918042657 918007134297530065 918009716277551040 20637754397 20637754430 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
