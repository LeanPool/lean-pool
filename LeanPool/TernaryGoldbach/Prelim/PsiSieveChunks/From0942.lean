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

/-- Prime counts and logarithm checkpoints from `234383703` through `234641824`. -/
def gs942 : List (ℕ × ℕ × ℕ) := [(6438, 19272497552, 19272497557), (5994, 0, 0), (6322, 0, 0),
  (6476, 0, 0), (6591, 0, 0), (6630, 0, 0), (6997, 0, 0), (7035, 0, 0), (6630, 0, 0), (6707, 0, 0),
  (6765, 0, 0), (6997, 0, 0), (6727, 0, 0), (6341, 0, 0), (6341, 0, 0), (6399, 0, 0), (6341, 0, 0),
  (6187, 0, 0), (6361, 0, 0), (6322, 0, 0), (6264, 0, 0), (5917, 0, 0), (6245, 0, 0), (6110, 0, 0),
  (6168, 0, 0), (6302, 0, 0), (6592, 0, 0), (6207, 0, 0), (6322, 0, 0), (6225, 0, 0), (6129, 0, 0),
  (6053, 0, 0), (6264, 0, 0), (6553, 0, 0), (6920, 0, 0), (6900, 0, 0), (6708, 0, 0), (6438, 0, 0),
  (6418, 0, 0), (6785, 0, 0)]

theorem chunk942 : resEqT (outerT3 2 1 1 10 234383703 234359521901086456 234360864583472399
  19272470045 19272470125 gs942)
    234641824 234617683826237119 234619026878231877 19273570719 19273570793 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
