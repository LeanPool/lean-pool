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

/-- Prime counts and logarithm checkpoints from `200402740` through `200812651`. -/
def gs855 : List (ℕ × ℕ × ℕ) := [(10705, 19115893013, 19115893018), (10324, 0, 0), (10514, 0, 0),
  (10629, 0, 0), (10668, 0, 0), (10438, 0, 0), (9826, 0, 0), (9865, 0, 0), (10667, 0, 0), (10878, 0,
  0), (10897, 0, 0), (11070, 0, 0), (10973, 0, 0), (11012, 0, 0), (10935, 0, 0), (11337, 0, 0),
  (11395, 0, 0), (12292, 0, 0), (12007, 0, 0), (11394, 0, 0), (11528, 0, 0), (11605, 0, 0), (11357,
  0, 0), (11509, 0, 0), (11165, 0, 0), (10917, 0, 0), (11127, 0, 0), (11471, 0, 0), (11777, 0, 0),
  (11662, 0, 0), (11204, 0, 0), (10898, 0, 0), (10917, 0, 0), (11318, 0, 0), (11242, 0, 0), (11280,
  0, 0), (11108, 0, 0)]

theorem chunk855 : resEqT (outerT3 2 1 1 10 200402740 200385133026445542 200386385818414676
  19115839525 19115839677 gs855)
    200812651 200795705261904647 200796959243618185 19117882868 19117883022 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
