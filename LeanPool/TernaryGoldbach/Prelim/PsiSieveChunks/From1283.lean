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

/-- Prime counts and logarithm checkpoints from `372849566` through `373163106`. -/
def gs1283 : List (ℕ × ℕ × ℕ) := [(7461, 19736705596, 19736705601), (7382, 0, 0), (7145, 0, 0),
  (7027, 0, 0), (7283, 0, 0), (7500, 0, 0), (7481, 0, 0), (7342, 0, 0), (7816, 0, 0), (7678, 0, 0),
  (7382, 0, 0), (7422, 0, 0), (7224, 0, 0), (7421, 0, 0), (7797, 0, 0), (7757, 0, 0), (7974, 0, 0),
  (8448, 0, 0), (8389, 0, 0), (8665, 0, 0), (8191, 0, 0), (8250, 0, 0), (8389, 0, 0), (8428, 0, 0),
  (8389, 0, 0), (8448, 0, 0), (8053, 0, 0), (8626, 0, 0), (8428, 0, 0), (8034, 0, 0), (7737, 0, 0),
  (7678, 0, 0), (8152, 0, 0), (8310, 0, 0), (8053, 0, 0), (7994, 0, 0), (7619, 0, 0), (7244, 0, 0),
  (7442, 0, 0), (7481, 0, 0)]

theorem chunk1283 : resEqT (outerT3 2 1 1 10 372849566 372818408786444644 372820097123898001
  19736685553 19736685620 gs1283)
    373163106 373131912791883589 373133601464608050 19737526131 19737526193 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
