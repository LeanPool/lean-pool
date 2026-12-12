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

/-- Prime counts and logarithm checkpoints from `265817602` through `266225652`. -/
def gs1020 : List (ℕ × ℕ × ℕ) := [(11330, 19398363545, 19398363550), (11640, 0, 0), (11506, 0, 0),
  (11712, 0, 0), (11606, 0, 0), (11832, 0, 0), (12094, 0, 0), (12014, 0, 0), (11856, 0, 0), (11548,
  0, 0), (11402, 0, 0), (11200, 0, 0), (11390, 0, 0), (11286, 0, 0), (11562, 0, 0), (11812, 0, 0),
  (11204, 0, 0), (11290, 0, 0), (11282, 0, 0), (11580, 0, 0), (11278, 0, 0), (12170, 0, 0), (11952,
  0, 0), (11442, 0, 0), (11736, 0, 0), (12222, 0, 0), (11578, 0, 0), (11546, 0, 0), (11580, 0, 0),
  (11730, 0, 0), (11788, 0, 0), (12086, 0, 0), (11556, 0, 0), (11854, 0, 0), (12386, 0, 0)]

theorem chunk1020 : resEqT (outerT3 2 1 1 10 265817602 265806438027931736 265807871708344081
  19398320873 19398320977 gs1020)
    266225652 266213449816800122 266214884418070353 19399854771 19399854876 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
