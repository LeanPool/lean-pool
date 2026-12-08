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

/-- Prime counts and logarithm checkpoints from `741384696` through `741807610`. -/
def gs2185 : List (ℕ × ℕ × ℕ) := [(25954, 20424065211, 20424065216), (25032, 0, 0), (24716, 0, 0),
  (24594, 0, 0), (25116, 0, 0), (24508, 0, 0), (24620, 0, 0), (24712, 0, 0), (24354, 0, 0), (24324,
  0, 0), (25022, 0, 0), (24928, 0, 0), (25392, 0, 0), (25110, 0, 0), (24954, 0, 0), (24980, 0, 0),
  (24598, 0, 0)]

theorem chunk2185 : resEqT (outerT3 2 1 1 10 741384696 741359254279337884 741361602089079944
  20424030187 20424030223 gs2185)
    741807610 741783385255868040 741785733762770321 20424600463 20424600501 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
