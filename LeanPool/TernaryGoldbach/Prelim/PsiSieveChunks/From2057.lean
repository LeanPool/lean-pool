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

/-- Prime counts and logarithm checkpoints from `688562388` through `688975829`. -/
def gs2057 : List (ℕ × ℕ × ℕ) := [(25800, 20350153953, 20350153958), (25368, 0, 0), (26190, 0, 0),
  (25992, 0, 0), (26362, 0, 0), (26240, 0, 0), (26328, 0, 0), (26508, 0, 0), (26070, 0, 0), (26172,
  0, 0), (26192, 0, 0), (25215, 0, 0), (25460, 0, 0), (25052, 0, 0), (25012, 0, 0), (25480, 0, 0)]

theorem chunk2057 : resEqT (outerT3 2 1 1 10 688562388 688536513710420849 688538775355342346
  20350116467 20350116507 gs2057)
    688975829 688949382587197380 688951644993836951 20350716727 20350716767 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
