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

/-- Prime counts and logarithm checkpoints from `967185491` through `967595871`. -/
def gs2734 : List (ℕ × ℕ × ℕ) := [(27974, 20689929776, 20689929781), (28304, 0, 0), (28926, 0, 0),
  (28325, 0, 0), (26919, 0, 0), (27229, 0, 0), (27001, 0, 0), (27002, 0, 0), (26877, 0, 0), (26836,
  0, 0), (27146, 0, 0), (27333, 0, 0), (26981, 0, 0), (26919, 0, 0), (26608, 0, 0)]

theorem chunk2734 : resEqT (outerT3 2 1 1 10 967185491 967151265992524953 967153909570728347
  20689900838 20689900870 gs2734)
    967595871 967560081652589478 967562725790224111 20690325054 20690325085 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
