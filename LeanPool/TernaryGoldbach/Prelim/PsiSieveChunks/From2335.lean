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

/-- Prime counts and logarithm checkpoints from `802632603` through `803037584`. -/
def gs2335 : List (ℕ × ℕ × ℕ) := [(25774, 20503439746, 20503439751), (25835, 0, 0), (25856, 0, 0),
  (26224, 0, 0), (26574, 0, 0), (25651, 0, 0), (25077, 0, 0), (24605, 0, 0), (25097, 0, 0), (25097,
  0, 0), (25036, 0, 0), (24995, 0, 0), (25057, 0, 0), (24892, 0, 0), (24524, 0, 0), (24687, 0, 0)]

theorem chunk2335 : resEqT (outerT3 2 1 1 10 802632603 802601715576365081 802604137947282220
  20503407619 20503407654 gs2335)
    803037584 803004981239882497 803007404231565929 20503912059 20503912093 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
