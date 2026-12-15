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

/-- Prime counts and logarithm checkpoints from `818315608` through `818729388`. -/
def gs2373 : List (ℕ × ℕ × ℕ) := [(26150, 20522790602, 20522790607), (26320, 0, 0), (26052, 0, 0),
  (26306, 0, 0), (26092, 0, 0), (26114, 0, 0), (25504, 0, 0), (25430, 0, 0), (25864, 0, 0), (25748,
  0, 0), (25434, 0, 0), (25788, 0, 0), (25872, 0, 0), (25848, 0, 0), (26082, 0, 0), (25176, 0, 0)]

theorem chunk2373 : resEqT (outerT3 2 1 1 10 818315608 818289576755982789 818292023518367388
  20522758632 20522758667 gs2373)
    818729388 818704613298827174 818707060700599624 20523264153 20523264188 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
