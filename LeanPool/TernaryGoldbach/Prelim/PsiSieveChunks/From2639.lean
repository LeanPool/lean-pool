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

/-- Prime counts and logarithm checkpoints from `928017637` through `928433475`. -/
def gs2639 : List (ℕ × ℕ × ℕ) := [(25832, 20648589129, 20648589134), (25998, 0, 0), (26328, 0, 0),
  (25811, 0, 0), (26349, 0, 0), (26224, 0, 0), (25833, 0, 0), (25997, 0, 0), (25771, 0, 0), (25729,
  0, 0), (25688, 0, 0), (26163, 0, 0), (26369, 0, 0), (25585, 0, 0), (25854, 0, 0), (26307, 0, 0)]

theorem chunk2639 : resEqT (outerT3 2 1 1 10 928017637 927982543077519448 927985140020222929
  20648561280 20648561313 gs2639)
    928433475 928398677765194866 928401275272558992 20649009269 20649009303 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
