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

/-- Prime counts and logarithm checkpoints from `875426476` through `875829696`. -/
def gs2511 : List (ℕ × ℕ × ℕ) := [(29282, 20590255173, 20590255178), (29218, 0, 0), (28910, 0, 0),
  (29424, 0, 0), (30030, 0, 0), (29564, 0, 0), (29116, 0, 0), (28601, 0, 0), (29404, 0, 0), (28581,
  0, 0), (27984, 0, 0), (27674, 0, 0), (27654, 0, 0), (27778, 0, 0)]

theorem chunk2511 : resEqT (outerT3 2 1 1 10 875426476 875397080686534187 875399615660013566
  20590221713 20590221745 gs2511)
    875829696 875798429450799661 875800965066095929 20590682205 20590682236 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
