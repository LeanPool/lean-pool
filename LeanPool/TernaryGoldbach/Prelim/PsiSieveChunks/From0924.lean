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

/-- Prime counts and logarithm checkpoints from `227520493` through `227922480`. -/
def gs924 : List (ℕ × ℕ × ℕ) := [(12451, 19242805592, 19242805597), (11893, 0, 0), (11931, 0, 0),
  (11008, 0, 0), (11392, 0, 0), (11104, 0, 0), (11489, 0, 0), (11527, 0, 0), (11874, 0, 0), (11489,
  0, 0), (10623, 0, 0), (10893, 0, 0), (10546, 0, 0), (9930, 0, 0), (9949, 0, 0), (9700, 0, 0),
  (9545, 0, 0), (9546, 0, 0), (9256, 0, 0), (9276, 0, 0), (9199, 0, 0), (9315, 0, 0), (9430, 0, 0),
  (9315, 0, 0), (9257, 0, 0), (9507, 0, 0), (9564, 0, 0), (9585, 0, 0), (9699, 0, 0), (10104, 0, 0),
  (9892, 0, 0), (9565, 0, 0), (9276, 0, 0), (9315, 0, 0), (9142, 0, 0), (9218, 0, 0), (8815, 0, 0),
  (8545, 0, 0), (8738, 0, 0), (9084, 0, 0)]

theorem chunk924 : resEqT (outerT3 2 1 1 10 227520493 227502776818693674 227504103262142824
  19242750807 19242750938 gs924)
    227922480 227901446780846401 227902774148573354 19244516067 19244516191 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
