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

/-- Prime counts and logarithm checkpoints from `832911666` through `833311852`. -/
def gs2408 : List (ℕ × ℕ × ℕ) := [(28141, 20540471935, 20540471940), (28429, 0, 0), (29140, 0, 0),
  (28992, 0, 0), (28960, 0, 0), (28854, 0, 0), (29276, 0, 0), (28584, 0, 0), (28578, 0, 0), (29052,
  0, 0), (29090, 0, 0), (27957, 0, 0), (27423, 0, 0), (27710, 0, 0)]

theorem chunk2408 : resEqT (outerT3 2 1 1 10 832911666 832882087242186459 832884557515258097
  20540438133 20540438170 gs2408)
    833311852 833282198766160718 833284669708085683 20540918486 20540918518 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
