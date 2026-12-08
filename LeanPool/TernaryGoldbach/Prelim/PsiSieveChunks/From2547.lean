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

/-- Prime counts and logarithm checkpoints from `890249135` through `890649382`. -/
def gs2547 : List (ℕ × ℕ × ℕ) := [(20979, 20607035471, 20607035476), (21102, 0, 0), (20917, 0, 0),
  (21144, 0, 0), (20752, 0, 0), (20649, 0, 0), (20814, 0, 0), (20546, 0, 0), (21082, 0, 0), (20566,
  0, 0), (20814, 0, 0), (21329, 0, 0), (21309, 0, 0), (21350, 0, 0), (21844, 0, 0), (21371, 0, 0),
  (21288, 0, 0), (21288, 0, 0), (21103, 0, 0)]

theorem chunk2547 : resEqT (outerT3 2 1 1 10 890249135 890210440461756413 890212994160906636
  20607011892 20607011927 gs2547)
    890649382 890610818232493111 890613372391683860 20607461381 20607461413 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
