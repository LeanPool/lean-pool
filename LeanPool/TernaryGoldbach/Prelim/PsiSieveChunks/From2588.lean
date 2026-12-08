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

/-- Prime counts and logarithm checkpoints from `906898985` through `907304108`. -/
def gs2588 : List (ℕ × ℕ × ℕ) := [(14129, 20625557206, 20625557211), (14624, 0, 0), (14871, 0, 0),
  (15821, 0, 0), (15820, 0, 0), (16150, 0, 0), (15676, 0, 0), (16151, 0, 0), (16521, 0, 0), (15615,
  0, 0), (16232, 0, 0), (16254, 0, 0), (16419, 0, 0), (16191, 0, 0), (16687, 0, 0), (16543, 0, 0),
  (16893, 0, 0), (16501, 0, 0), (17037, 0, 0), (17265, 0, 0), (16563, 0, 0), (16625, 0, 0), (17326,
  0, 0), (16852, 0, 0), (16357, 0, 0)]

theorem chunk2588 : resEqT (outerT3 2 1 1 10 906898985 906852884685899742 906855452468160653
  20625541609 20625541650 gs2588)
    907304108 907260140214747086 907262708350678617 20625988224 20625988262 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
