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

/-- Prime counts and logarithm checkpoints from `851093722` through `851510046`. -/
def gs2452 : List (ℕ × ℕ × ℕ) := [(26156, 20562063541, 20562063546), (26394, 0, 0), (25716, 0, 0),
  (25450, 0, 0), (26150, 0, 0), (26758, 0, 0), (27000, 0, 0), (26252, 0, 0), (26178, 0, 0), (26590,
  0, 0), (26202, 0, 0), (25550, 0, 0), (26280, 0, 0), (26242, 0, 0), (25128, 0, 0), (24278, 0, 0)]

theorem chunk2452 : resEqT (outerT3 2 1 1 10 851093722 851067830746184633 851070328386941799
  20562032797 20562032830 gs2452)
    851510046 851486169986832965 851488668249972313 20562521838 20562521872 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
