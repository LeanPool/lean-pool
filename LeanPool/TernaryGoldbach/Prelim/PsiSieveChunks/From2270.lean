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

/-- Prime counts and logarithm checkpoints from `775927982` through `776329081`. -/
def gs2270 : List (ℕ × ℕ × ℕ) := [(13449, 20469587597, 20469587602), (13878, 0, 0), (13818, 0, 0),
  (14186, 0, 0), (14247, 0, 0), (14534, 0, 0), (14514, 0, 0), (14370, 0, 0), (15209, 0, 0), (15599,
  0, 0), (15312, 0, 0), (15373, 0, 0), (15046, 0, 0), (14657, 0, 0), (13633, 0, 0), (13777, 0, 0),
  (14063, 0, 0), (14371, 0, 0), (14247, 0, 0), (14596, 0, 0), (14554, 0, 0), (14964, 0, 0), (14514,
  0, 0), (14555, 0, 0), (13695, 0, 0), (13490, 0, 0), (13306, 0, 0), (13142, 0, 0)]

theorem chunk2270 : resEqT (outerT3 2 1 1 10 775927982 775885720105162975 775888107617479264
  20469570250 20469570285 gs2270)
    776329081 776286089271860903 776288477146275955 20470087040 20470087083 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
