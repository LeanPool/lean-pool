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

/-- Prime counts and logarithm checkpoints from `867185929` through `867610012`. -/
def gs2491 : List (ℕ × ℕ × ℕ) := [(28299, 20580796593, 20580796598), (27765, 0, 0), (27579, 0, 0),
  (27538, 0, 0), (27765, 0, 0), (28155, 0, 0), (28300, 0, 0), (28814, 0, 0), (28753, 0, 0), (29246,
  0, 0), (29215, 0, 0), (29254, 0, 0), (28458, 0, 0), (27312, 0, 0), (27630, 0, 0)]

theorem chunk2491 : resEqT (outerT3 2 1 1 10 867185929 867155332747890070 867157854558381617
  20580763944 20580763979 gs2491)
    867610012 867582799975591810 867585322463826629 20581252861 20581252895 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
