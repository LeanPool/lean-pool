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

/-- Prime counts and logarithm checkpoints from `526283084` through `526687025`. -/
def gs1661 : List (ℕ × ℕ × ℕ) := [(9720, 20081368275, 20081368280), (9980, 0, 0), (10202, 0, 0),
  (10021, 0, 0), (10082, 0, 0), (10041, 0, 0), (10202, 0, 0), (10121, 0, 0), (10282, 0, 0), (10664,
  0, 0), (10362, 0, 0), (10785, 0, 0), (10563, 0, 0), (10523, 0, 0), (10423, 0, 0), (10323, 0, 0),
  (10583, 0, 0), (10222, 0, 0), (10041, 0, 0), (9660, 0, 0), (9660, 0, 0), (10483, 0, 0), (10865, 0,
  0), (10744, 0, 0), (11045, 0, 0), (10945, 0, 0), (10724, 0, 0), (10785, 0, 0), (10503, 0, 0),
  (10283, 0, 0), (10724, 0, 0), (11367, 0, 0), (11346, 0, 0), (11608, 0, 0), (12090, 0, 0), (11447,
  0, 0), (11950, 0, 0), (12572, 0, 0)]

theorem chunk1661 : resEqT (outerT3 2 1 1 10 526283084 526246922396544627 526248916016723570
  20081349779 20081349835 gs1661)
    526687025 526653818293560014 526655812325003781 20082117021 20082117078 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
