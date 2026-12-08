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

/-- Prime counts and logarithm checkpoints from `851510046` through `851926488`. -/
def gs2453 : List (ℕ × ℕ × ℕ) := [(24354, 20562550454, 20562550459), (24420, 0, 0), (25050, 0, 0),
  (25248, 0, 0), (25090, 0, 0), (25260, 0, 0), (25824, 0, 0), (25610, 0, 0), (25960, 0, 0), (26724,
  0, 0), (26784, 0, 0), (26598, 0, 0), (26612, 0, 0), (26938, 0, 0), (28038, 0, 0), (27932, 0, 0)]

theorem chunk2453 : resEqT (outerT3 2 1 1 10 851510046 851486169986832965 851488668249972313
  20562521838 20562521872 gs2453)
    851926488 851898967210251079 851901466088208804 20563010782 20563010814 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
