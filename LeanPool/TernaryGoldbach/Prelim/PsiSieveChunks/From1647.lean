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

/-- Prime counts and logarithm checkpoints from `520659402` through `521070333`. -/
def gs1647 : List (ℕ × ℕ × ℕ) := [(12164, 20070630007, 20070630012), (12344, 0, 0), (12283, 0, 0),
  (12746, 0, 0), (12745, 0, 0), (12706, 0, 0), (12625, 0, 0), (12745, 0, 0), (13147, 0, 0), (12725,
  0, 0), (12886, 0, 0), (12606, 0, 0), (12304, 0, 0), (11581, 0, 0), (11642, 0, 0), (11681, 0, 0),
  (11582, 0, 0), (11621, 0, 0), (11763, 0, 0), (11521, 0, 0), (11260, 0, 0), (11843, 0, 0), (11943,
  0, 0), (11922, 0, 0), (12304, 0, 0), (12064, 0, 0), (12183, 0, 0), (11984, 0, 0), (11962, 0, 0),
  (11582, 0, 0), (11281, 0, 0), (11601, 0, 0), (11843, 0, 0), (11742, 0, 0)]

theorem chunk1647 : resEqT (outerT3 2 1 1 10 520659402 520625930226454224 520627917786035928
  20070606617 20070606676 gs1647)
    521070333 521036442170046203 521038430205463475 20071395561 20071395612 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
