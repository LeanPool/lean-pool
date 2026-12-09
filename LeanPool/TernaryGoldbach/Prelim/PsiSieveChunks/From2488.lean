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

/-- Prime counts and logarithm checkpoints from `865942731` through `866347482`. -/
def gs2488 : List (ℕ × ℕ × ℕ) := [(28668, 20579362437, 20579362442), (27968, 0, 0), (27536, 0, 0),
  (27063, 0, 0), (27001, 0, 0), (27434, 0, 0), (27330, 0, 0), (27104, 0, 0), (27310, 0, 0), (26590,
  0, 0), (26981, 0, 0), (26487, 0, 0), (25828, 0, 0), (25911, 0, 0), (25540, 0, 0)]

theorem chunk2488 : resEqT (outerT3 2 1 1 10 865942731 865912545663674131 865915065628226677
  20579329317 20579329351 gs2488)
    866347482 866314525971704952 866317046545556437 20579796620 20579796652 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
