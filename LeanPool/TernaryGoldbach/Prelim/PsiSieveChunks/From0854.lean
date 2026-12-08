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

/-- Prime counts and logarithm checkpoints from `200000000` through `200402740`. -/
def gs854 : List (ℕ × ℕ × ℕ) := [(9961, 19113877726, 19113877731), (10035, 0, 0), (10131, 0, 0),
  (10303, 0, 0), (10246, 0, 0), (10552, 0, 0), (10857, 0, 0), (10705, 0, 0), (11374, 0, 0), (10819,
  0, 0), (10762, 0, 0), (11317, 0, 0), (11163, 0, 0), (10686, 0, 0), (11221, 0, 0), (11737, 0, 0),
  (11489, 0, 0), (12234, 0, 0), (12273, 0, 0), (11928, 0, 0), (11776, 0, 0), (12808, 0, 0), (12674,
  0, 0), (13133, 0, 0), (13037, 0, 0), (12847, 0, 0), (12769, 0, 0), (12579, 0, 0), (12350, 0, 0),
  (12139, 0, 0), (12235, 0, 0), (11451, 0, 0), (11546, 0, 0), (10897, 0, 0), (10706, 0, 0)]

theorem chunk854 : resEqT (outerT3 2 1 1 10 200000000 199981676966312095 199982928536639182
  19113827912 19113827937 gs854)
    200402740 200385133026445542 200386385818414676 19115839525 19115839677 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
