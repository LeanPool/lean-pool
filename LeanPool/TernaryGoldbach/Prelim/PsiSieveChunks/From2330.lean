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

/-- Prime counts and logarithm checkpoints from `800577115` through `800991702`. -/
def gs2330 : List (ℕ × ℕ × ℕ) := [(25832, 20500875683, 20500875688), (25648, 0, 0), (25381, 0, 0),
  (24581, 0, 0), (24848, 0, 0), (25545, 0, 0), (26407, 0, 0), (25975, 0, 0), (25935, 0, 0), (25709,
  0, 0), (26673, 0, 0), (26366, 0, 0), (26078, 0, 0), (26919, 0, 0), (26427, 0, 0), (26263, 0, 0)]

theorem chunk2330 : resEqT (outerT3 2 1 1 10 800577115 800546358830207447 800548777812277448
  20500843401 20500843438 gs2330)
    800991702 800961259812477967 800963679450045557 20501361129 20501361165 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
