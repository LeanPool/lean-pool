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

/-- Prime counts and logarithm checkpoints from `827905856` through `828324150`. -/
def gs2396 : List (ℕ × ℕ × ℕ) := [(26655, 20534442198, 20534442203), (27085, 0, 0), (27538, 0, 0),
  (27353, 0, 0), (28277, 0, 0), (28339, 0, 0), (27599, 0, 0), (28277, 0, 0), (28031, 0, 0), (27784,
  0, 0), (27456, 0, 0), (27497, 0, 0), (28791, 0, 0), (28722, 0, 0), (28890, 0, 0)]

theorem chunk2396 : resEqT (outerT3 2 1 1 10 827905856 827874964471189427 827877426479366813
  20534409987 20534410023 gs2396)
    828324150 828295657754001165 828298120452732899 20534915104 20534915140 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
