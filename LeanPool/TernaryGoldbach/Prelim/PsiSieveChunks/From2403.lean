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

/-- Prime counts and logarithm checkpoints from `830801266` through `831227080`. -/
def gs2403 : List (ℕ × ℕ × ℕ) := [(27516, 20537934291, 20537934296), (27294, 0, 0), (28532, 0, 0),
  (29194, 0, 0), (28850, 0, 0), (28948, 0, 0), (28850, 0, 0), (29200, 0, 0), (28344, 0, 0), (27933,
  0, 0), (28590, 0, 0), (28344, 0, 0), (28097, 0, 0), (28015, 0, 0), (28107, 0, 0)]

theorem chunk2403 : resEqT (outerT3 2 1 1 10 830801266 830773578789869796 830776045587193008
  20537901155 20537901190 gs2403)
    831227080 831199375537435626 831201843043486983 20538413560 20538413596 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
