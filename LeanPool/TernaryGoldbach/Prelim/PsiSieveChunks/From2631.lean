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

/-- Prime counts and logarithm checkpoints from `924699661` through `925120031`. -/
def gs2631 : List (ℕ × ℕ × ℕ) := [(28801, 20645010695, 20645010700), (28966, 0, 0), (28512, 0, 0),
  (28016, 0, 0), (28223, 0, 0), (28470, 0, 0), (27665, 0, 0), (27769, 0, 0), (26902, 0, 0), (26984,
  0, 0), (27603, 0, 0), (27583, 0, 0), (28017, 0, 0), (28533, 0, 0), (28326, 0, 0)]

theorem chunk2631 : resEqT (outerT3 2 1 1 10 924699661 924667644701357344 924670236673812795
  20644979536 20644979569 gs2631)
    925120031 925087505975765521 925090098564997792 20645434032 20645434065 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
