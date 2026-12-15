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

/-- Prime counts and logarithm checkpoints from `834557596` through `834974992`. -/
def gs2412 : List (ℕ × ℕ × ℕ) := [(26376, 20542443919, 20542443924), (26588, 0, 0), (26922, 0, 0),
  (26338, 0, 0), (26108, 0, 0), (25620, 0, 0), (26082, 0, 0), (25558, 0, 0), (25908, 0, 0), (25950,
  0, 0), (25116, 0, 0), (25896, 0, 0), (25820, 0, 0), (25990, 0, 0), (26628, 0, 0), (26496, 0, 0)]

theorem chunk2412 : resEqT (outerT3 2 1 1 10 834557596 834531089901054111 834533562863856457
  20542412300 20542412334 gs2412)
    834974992 834948906777943148 834951380376852653 20542912315 20542912348 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
