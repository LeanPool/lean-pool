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

/-- Prime counts and logarithm checkpoints from `849443710` through `849858150`. -/
def gs2448 : List (ℕ × ℕ × ℕ) := [(26838, 20560123826, 20560123831), (26852, 0, 0), (26640, 0, 0),
  (26316, 0, 0), (26086, 0, 0), (26534, 0, 0), (26004, 0, 0), (26542, 0, 0), (26906, 0, 0), (26814,
  0, 0), (26404, 0, 0), (25394, 0, 0), (25152, 0, 0), (24060, 0, 0), (24126, 0, 0), (23772, 0, 0)]

theorem chunk2448 : resEqT (outerT3 2 1 1 10 849443710 849418279619812432 849420774859146034
  20560092217 20560092250 gs2448)
    849858150 849834790628446111 849837286486492314 20560579995 20560580028 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
