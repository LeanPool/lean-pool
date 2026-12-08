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

/-- Prime counts and logarithm checkpoints from `921773536` through `922181088`. -/
def gs2624 : List (ℕ × ℕ × ℕ) := [(28560, 20641841110, 20641841115), (28346, 0, 0), (29278, 0, 0),
  (28898, 0, 0), (28380, 0, 0), (29190, 0, 0), (29050, 0, 0), (29190, 0, 0), (29202, 0, 0), (29612,
  0, 0), (29406, 0, 0), (29472, 0, 0), (29128, 0, 0), (29840, 0, 0)]

theorem chunk2624 : resEqT (outerT3 2 1 1 10 921773536 921745367674999470 921747955198934250
  20641810113 20641810145 gs2624)
    922181088 922151685102245283 922154273248097844 20642252156 20642252187 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
