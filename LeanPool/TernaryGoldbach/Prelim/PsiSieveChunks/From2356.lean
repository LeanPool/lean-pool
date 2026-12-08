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

/-- Prime counts and logarithm checkpoints from `811275196` through `811688640`. -/
def gs2356 : List (ℕ × ℕ × ℕ) := [(23432, 20514146764, 20514146769), (23530, 0, 0), (24620, 0, 0),
  (24742, 0, 0), (24230, 0, 0), (23590, 0, 0), (23498, 0, 0), (23428, 0, 0), (23546, 0, 0), (23866,
  0, 0), (24162, 0, 0), (24410, 0, 0), (24886, 0, 0), (25226, 0, 0), (25678, 0, 0), (25052, 0, 0),
  (25548, 0, 0)]

theorem chunk2356 : resEqT (outerT3 2 1 1 10 811275196 811252534815344977 811254970536920417
  20514117867 20514117902 gs2356)
    811688640 811663498941163367 811665935263981704 20514627362 20514627395 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
