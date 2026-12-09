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

/-- Prime counts and logarithm checkpoints from `871707516` through `872129403`. -/
def gs2502 : List (ℕ × ℕ × ℕ) := [(27216, 20585995727, 20585995732), (27421, 0, 0), (27360, 0, 0),
  (27113, 0, 0), (26783, 0, 0), (27380, 0, 0), (28637, 0, 0), (28183, 0, 0), (28636, 0, 0), (28225,
  0, 0), (28863, 0, 0), (29295, 0, 0), (28843, 0, 0), (28657, 0, 0), (29275, 0, 0)]

theorem chunk2502 : resEqT (outerT3 2 1 1 10 871707516 871675682893480500 871678211939425470
  20585964493 20585964526 gs2502)
    872129403 872098996718732476 872101526428789087 20586448352 20586448385 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
