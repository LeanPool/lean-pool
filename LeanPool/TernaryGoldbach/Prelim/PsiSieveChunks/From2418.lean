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

/-- Prime counts and logarithm checkpoints from `837043138` through `837446970`. -/
def gs2418 : List (ℕ × ℕ × ℕ) := [(28994, 20545420801, 20545420806), (28134, 0, 0), (28516, 0, 0),
  (28730, 0, 0), (28696, 0, 0), (28668, 0, 0), (29282, 0, 0), (28918, 0, 0), (29036, 0, 0), (29232,
  0, 0), (28765, 0, 0), (28827, 0, 0), (28746, 0, 0), (29288, 0, 0)]

theorem chunk2418 : resEqT (outerT3 2 1 1 10 837043138 837015235697992265 837017712575534912
  20545386149 20545386183 gs2418)
    837446970 837418094024223459 837420571577694431 20545868483 20545868519 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
