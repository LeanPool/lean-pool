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

/-- Prime counts and logarithm checkpoints from `877498866` through `877920229`. -/
def gs2516 : List (ℕ × ℕ × ℕ) := [(22776, 20592612174, 20592612179), (22693, 0, 0), (23209, 0, 0),
  (23106, 0, 0), (22961, 0, 0), (23003, 0, 0), (23621, 0, 0), (23806, 0, 0), (24939, 0, 0), (24609,
  0, 0), (23435, 0, 0), (23642, 0, 0), (23085, 0, 0), (22962, 0, 0), (23127, 0, 0), (23559, 0, 0),
  (23806, 0, 0), (23024, 0, 0)]

theorem chunk2516 : resEqT (outerT3 2 1 1 10 877498866 877462396971723858 877464935001599962
  20592586204 20592586238 gs2516)
    877920229 877884529037438190 877887067614653234 20593066273 20593066309 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
