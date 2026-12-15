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

/-- Prime counts and logarithm checkpoints from `800991702` through `801393432`. -/
def gs2331 : List (ℕ × ℕ × ℕ) := [(26161, 20501393803, 20501393808), (26284, 0, 0), (26488, 0, 0),
  (25669, 0, 0), (25607, 0, 0), (25156, 0, 0), (25362, 0, 0), (25874, 0, 0), (26735, 0, 0), (28272,
  0, 0), (27982, 0, 0), (27678, 0, 0), (27898, 0, 0), (28140, 0, 0), (28424, 0, 0)]

theorem chunk2331 : resEqT (outerT3 2 1 1 10 800991702 800961259812477967 800963679450045557
  20501361129 20501361165 gs2331)
    801393432 801365407760819144 801367828058821297 20501862543 20501862577 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
