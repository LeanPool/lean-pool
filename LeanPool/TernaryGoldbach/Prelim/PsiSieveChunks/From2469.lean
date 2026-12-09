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

/-- Prime counts and logarithm checkpoints from `858134700` through `858555472`. -/
def gs2469 : List (ℕ × ℕ × ℕ) := [(26100, 20570302050, 20570302055), (25930, 0, 0), (26426, 0, 0),
  (26812, 0, 0), (26322, 0, 0), (25868, 0, 0), (25764, 0, 0), (26098, 0, 0), (26820, 0, 0), (26736,
  0, 0), (26454, 0, 0), (25698, 0, 0), (26184, 0, 0), (26478, 0, 0), (26376, 0, 0), (26706, 0, 0)]

theorem chunk2469 : resEqT (outerT3 2 1 1 10 858134700 858108567225829624 858111075422235356
  20570271622 20570271656 gs2469)
    858555472 858529172260774983 858531681084069966 20570761833 20570761867 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
