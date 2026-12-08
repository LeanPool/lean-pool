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

/-- Prime counts and logarithm checkpoints from `717375742` through `717781015`. -/
def gs2127 : List (ℕ × ℕ × ℕ) := [(25979, 20391146520, 20391146525), (25796, 0, 0), (25674, 0, 0),
  (25224, 0, 0), (25837, 0, 0), (25368, 0, 0), (25816, 0, 0), (25714, 0, 0), (25246, 0, 0), (25633,
  0, 0), (24532, 0, 0), (24165, 0, 0), (24470, 0, 0), (24471, 0, 0), (25429, 0, 0), (25919, 0, 0)]

theorem chunk2127 : resEqT (outerT3 2 1 1 10 717375742 717348154182097600 717350462925430762
  20391110288 20391110328 gs2127)
    717781015 717753391996048862 717755701441552234 20391675067 20391675108 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
