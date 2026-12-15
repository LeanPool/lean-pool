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

/-- Prime counts and logarithm checkpoints from `933780290` through `934195550`. -/
def gs2653 : List (ℕ × ℕ × ℕ) := [(23857, 20654777279, 20654777284), (23940, 0, 0), (24641, 0, 0),
  (24498, 0, 0), (25324, 0, 0), (26087, 0, 0), (25944, 0, 0), (25716, 0, 0), (26005, 0, 0), (25572,
  0, 0), (24436, 0, 0), (24002, 0, 0), (23465, 0, 0), (22928, 0, 0), (22886, 0, 0), (22949, 0, 0),
  (23010, 0, 0)]

theorem chunk2653 : resEqT (outerT3 2 1 1 10 933780290 933743031770893704 933745635424530141
  20654751717 20654751750 gs2653)
    934195550 934158051885461747 934160656066012964 20655196327 20655196359 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
