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

/-- Prime counts and logarithm checkpoints from `907304108` through `907706600`. -/
def gs2589 : List (ℕ × ℕ × ℕ) := [(16275, 20626006177, 20626006182), (16295, 0, 0), (17099, 0, 0),
  (17244, 0, 0), (16522, 0, 0), (16790, 0, 0), (16378, 0, 0), (16151, 0, 0), (15882, 0, 0), (16254,
  0, 0), (16007, 0, 0), (16357, 0, 0), (16625, 0, 0), (16811, 0, 0), (16563, 0, 0), (16770, 0, 0),
  (17286, 0, 0), (16728, 0, 0), (16955, 0, 0), (16750, 0, 0), (16955, 0, 0), (17657, 0, 0), (17801,
  0, 0), (18337, 0, 0)]

theorem chunk2589 : resEqT (outerT3 2 1 1 10 907304108 907260140214747086 907262708350678617
  20625988224 20625988262 gs2589)
    907706600 907664702526751716 907667271025944269 20626431739 20626431775 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
