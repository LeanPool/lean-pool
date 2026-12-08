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

/-- Prime counts and logarithm checkpoints from `211342918` through `211751743`. -/
def gs882 : List (ℕ × ℕ × ℕ) := [(11809, 19169048448, 19169048453), (11559, 0, 0), (11924, 0, 0),
  (12423, 0, 0), (12729, 0, 0), (12863, 0, 0), (12461, 0, 0), (12845, 0, 0), (12480, 0, 0), (12231,
  0, 0), (12595, 0, 0), (13036, 0, 0), (13266, 0, 0), (13037, 0, 0), (12710, 0, 0), (13094, 0, 0),
  (13362, 0, 0), (13382, 0, 0), (12921, 0, 0), (12692, 0, 0), (12787, 0, 0), (12941, 0, 0), (12500,
  0, 0), (12922, 0, 0), (13036, 0, 0), (13037, 0, 0), (13190, 0, 0), (13248, 0, 0), (12788, 0, 0),
  (12998, 0, 0), (12673, 0, 0), (13286, 0, 0)]

theorem chunk882 : resEqT (outerT3 2 1 1 10 211342918 211325651982221104 211326936435992536
  19168992504 19168992646 gs882)
    211751743 211736022628010924 211737308377232786 19170925051 19170925199 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
