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

/-- Prime counts and logarithm checkpoints from `712424962` through `712831666`. -/
def gs2115 : List (ℕ × ℕ × ℕ) := [(21180, 20384214875, 20384214880), (20858, 0, 0), (21046, 0, 0),
  (21404, 0, 0), (21286, 0, 0), (21006, 0, 0), (20774, 0, 0), (20872, 0, 0), (20840, 0, 0), (20482,
  0, 0), (20612, 0, 0), (21508, 0, 0), (22062, 0, 0), (22338, 0, 0), (21626, 0, 0), (21796, 0, 0),
  (21858, 0, 0), (22400, 0, 0), (22756, 0, 0)]

theorem chunk2115 : resEqT (outerT3 2 1 1 10 712424962 712404356384058934 712406656921516687
  20384185130 20384185169 gs2115)
    712831666 712809273194446566 712811574329399315 20384755837 20384755878 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
