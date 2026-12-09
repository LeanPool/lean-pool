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

/-- Prime counts and logarithm checkpoints from `927190324` through `927598463`. -/
def gs2637 : List (ℕ × ℕ × ℕ) := [(29094, 20647700790, 20647700795), (29486, 0, 0), (29568, 0, 0),
  (29465, 0, 0), (30064, 0, 0), (30312, 0, 0), (29136, 0, 0), (29114, 0, 0), (28970, 0, 0), (29218,
  0, 0), (29217, 0, 0), (28620, 0, 0), (28164, 0, 0), (27711, 0, 0)]

theorem chunk2637 : resEqT (outerT3 2 1 1 10 927190324 927158518689404560 927161114441115120
  20647669400 20647669430 gs2637)
    927598463 927564579752360429 927567176122966029 20648109490 20648109521 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
