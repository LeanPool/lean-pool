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

/-- Prime counts and logarithm checkpoints from `830386940` through `830801266`. -/
def gs2402 : List (ℕ × ℕ × ℕ) := [(28168, 20537436261, 20537436266), (27892, 0, 0), (28670, 0, 0),
  (27976, 0, 0), (28340, 0, 0), (27556, 0, 0), (27806, 0, 0), (27682, 0, 0), (27656, 0, 0), (26770,
  0, 0), (26700, 0, 0), (27146, 0, 0), (26658, 0, 0), (27208, 0, 0), (28098, 0, 0)]

theorem chunk2402 : resEqT (outerT3 2 1 1 10 830386940 830358348904187475 830360815028523254
  20537402324 20537402359 gs2402)
    830801266 830773578789869796 830776045587193008 20537901155 20537901190 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
