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

/-- Prime counts and logarithm checkpoints from `880815937` through `881224092`. -/
def gs2524 : List (ℕ × ℕ × ℕ) := [(21586, 20596383741, 20596383746), (21359, 0, 0), (21421, 0, 0),
  (20453, 0, 0), (20927, 0, 0), (21915, 0, 0), (21648, 0, 0), (21585, 0, 0), (21442, 0, 0), (21730,
  0, 0), (21730, 0, 0), (21689, 0, 0), (21854, 0, 0), (21854, 0, 0), (20824, 0, 0), (21195, 0, 0),
  (21792, 0, 0), (21462, 0, 0), (21689, 0, 0)]

theorem chunk2524 : resEqT (outerT3 2 1 1 10 880815937 880778166338565920 880780708883944193
  20596359221 20596359256 gs2524)
    881224092 881187152612840884 881189695642825712 20596822496 20596822529 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
