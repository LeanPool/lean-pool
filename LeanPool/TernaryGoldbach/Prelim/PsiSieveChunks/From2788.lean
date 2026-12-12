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

/-- Prime counts and logarithm checkpoints from `989582892` through `989984384`. -/
def gs2788 : List (ℕ × ℕ × ℕ) := [(27508, 20712821886, 20712821891), (28626, 0, 0), (29330, 0, 0),
  (28957, 0, 0), (30180, 0, 0), (28875, 0, 0), (29144, 0, 0), (28750, 0, 0), (28916, 0, 0), (28979,
  0, 0), (28626, 0, 0), (27964, 0, 0), (27881, 0, 0), (27756, 0, 0)]

theorem chunk2788 : resEqT (outerT3 2 1 1 10 989582892 989547484827509034 989550157917106467
  20712794077 20712794107 gs2788)
    989984384 989948715984576945 989951389635953876 20713199712 20713199742 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
