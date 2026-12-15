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

/-- Prime counts and logarithm checkpoints from `824955674` through `825377540`. -/
def gs2389 : List (ℕ × ℕ × ℕ) := [(26979, 20530872915, 20530872920), (28333, 0, 0), (28765, 0, 0),
  (27800, 0, 0), (27635, 0, 0), (26959, 0, 0), (27820, 0, 0), (27451, 0, 0), (28190, 0, 0), (28211,
  0, 0), (28272, 0, 0), (28927, 0, 0), (28670, 0, 0), (28962, 0, 0), (28892, 0, 0)]

theorem chunk2389 : resEqT (outerT3 2 1 1 10 824955674 824925209212660712 824927666285902441
  20530840197 20530840233 gs2389)
    825377540 825348929608297121 825351387385529686 20531351447 20531351481 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
