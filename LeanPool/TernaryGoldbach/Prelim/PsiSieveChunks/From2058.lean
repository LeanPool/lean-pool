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

/-- Prime counts and logarithm checkpoints from `688975829` through `689387626`. -/
def gs2058 : List (ℕ × ℕ × ℕ) := [(26017, 20350754506, 20350754511), (26124, 0, 0), (26380, 0, 0),
  (26472, 0, 0), (26114, 0, 0), (26652, 0, 0), (26199, 0, 0), (25909, 0, 0), (26040, 0, 0), (25386,
  0, 0), (25274, 0, 0), (25206, 0, 0), (25170, 0, 0), (24780, 0, 0), (24784, 0, 0), (25290, 0, 0)]

theorem chunk2058 : resEqT (outerT3 2 1 1 10 688975829 688949382587197380 688951644993836951
  20350716727 20350716767 gs2058)
    689387626 689362690975435092 689364954141289685 20351314244 20351314283 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
