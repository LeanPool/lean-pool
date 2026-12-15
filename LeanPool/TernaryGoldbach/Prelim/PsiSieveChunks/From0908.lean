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

/-- Prime counts and logarithm checkpoints from `221314833` through `221637564`. -/
def gs908 : List (ℕ × ℕ × ℕ) := [(8667, 19215135988, 19215135993), (8916, 0, 0), (8782, 0, 0),
  (8782, 0, 0), (8916, 0, 0), (8859, 0, 0), (8609, 0, 0), (8648, 0, 0), (8647, 0, 0), (8340, 0, 0),
  (8494, 0, 0), (8417, 0, 0), (8744, 0, 0), (8417, 0, 0), (8148, 0, 0), (8148, 0, 0), (8263, 0, 0),
  (8398, 0, 0), (7994, 0, 0), (7898, 0, 0), (7802, 0, 0), (7783, 0, 0), (7726, 0, 0), (7571, 0, 0),
  (7764, 0, 0), (7745, 0, 0), (7629, 0, 0), (7399, 0, 0), (7590, 0, 0), (7342, 0, 0), (7552, 0, 0),
  (7360, 0, 0), (7668, 0, 0), (7514, 0, 0), (7380, 0, 0), (7379, 0, 0), (7322, 0, 0), (7534, 0, 0),
  (8129, 0, 0), (8455, 0, 0)]

theorem chunk908 : resEqT (outerT3 2 1 1 10 221314833 221293746804209428 221295057115074119
  19215096781 19215096879 gs908)
    221637564 221615938268700175 221617249193484620 19216553967 19216554058 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
