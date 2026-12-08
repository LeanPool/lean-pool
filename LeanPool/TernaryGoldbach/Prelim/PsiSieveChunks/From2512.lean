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

/-- Prime counts and logarithm checkpoints from `875829696` through `876253141`. -/
def gs2512 : List (ℕ × ℕ × ℕ) := [(27922, 20590714097, 20590714102), (28395, 0, 0), (28911, 0, 0),
  (29569, 0, 0), (29446, 0, 0), (28643, 0, 0), (28601, 0, 0), (28890, 0, 0), (28828, 0, 0), (27470,
  0, 0), (27016, 0, 0), (27387, 0, 0), (27366, 0, 0), (27923, 0, 0), (27078, 0, 0)]

theorem chunk2512 : resEqT (outerT3 2 1 1 10 875829696 875798429450799661 875800965066095929
  20590682205 20590682236 gs2512)
    876253141 876220440082568365 876222976359166545 20591165566 20591165598 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
