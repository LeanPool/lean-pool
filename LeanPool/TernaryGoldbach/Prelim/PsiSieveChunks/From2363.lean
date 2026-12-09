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

/-- Prime counts and logarithm checkpoints from `814179238` through `814592166`. -/
def gs2363 : List (ℕ × ℕ × ℕ) := [(27023, 20517724281, 20517724286), (27125, 0, 0), (27269, 0, 0),
  (27064, 0, 0), (27946, 0, 0), (27659, 0, 0), (26490, 0, 0), (26715, 0, 0), (27003, 0, 0), (27802,
  0, 0), (28008, 0, 0), (28068, 0, 0), (28026, 0, 0), (28156, 0, 0), (28574, 0, 0)]

theorem chunk2363 : resEqT (outerT3 2 1 1 10 814179238 814149193807674852 814151634215734236
  20517691075 20517691113 gs2363)
    814592166 814564004754064348 814566445846151276 20518198118 20518198153 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
