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

/-- Prime counts and logarithm checkpoints from `699271722` through `699692106`. -/
def gs2083 : List (ℕ × ℕ × ℕ) := [(24048, 20365584341, 20365584346), (24156, 0, 0), (24252, 0, 0),
  (23920, 0, 0), (23732, 0, 0), (23758, 0, 0), (23828, 0, 0), (24732, 0, 0), (25288, 0, 0), (25776,
  0, 0), (25868, 0, 0), (24970, 0, 0), (25470, 0, 0), (25256, 0, 0), (25116, 0, 0), (25150, 0, 0),
  (25064, 0, 0)]

theorem chunk2083 : resEqT (outerT3 2 1 1 10 699271722 699247970620512477 699250249859864123
  20365549932 20365549975 gs2083)
    699692106 699667404950672414 699669684919067029 20366150928 20366150967 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
