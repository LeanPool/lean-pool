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

/-- Prime counts and logarithm checkpoints from `814592166` through `815014060`. -/
def gs2364 : List (ℕ × ℕ × ℕ) := [(28920, 20518233635, 20518233640), (28173, 0, 0), (28333, 0, 0),
  (28448, 0, 0), (27498, 0, 0), (27664, 0, 0), (28106, 0, 0), (28182, 0, 0), (28956, 0, 0), (28252,
  0, 0), (28178, 0, 0), (28230, 0, 0), (27316, 0, 0), (27876, 0, 0), (27762, 0, 0)]

theorem chunk2364 : resEqT (outerT3 2 1 1 10 814592166 814564004754064348 814566445846151276
  20518198118 20518198153 gs2364)
    815014060 814986705133414950 814989146937114722 20518715904 20518715941 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
