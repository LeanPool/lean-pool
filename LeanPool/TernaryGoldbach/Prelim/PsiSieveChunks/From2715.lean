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

/-- Prime counts and logarithm checkpoints from `959229606` through `959632894`. -/
def gs2715 : List (ℕ × ℕ × ℕ) := [(25750, 20681667868, 20681667873), (25584, 0, 0), (26990, 0, 0),
  (26515, 0, 0), (26846, 0, 0), (27776, 0, 0), (27673, 0, 0), (27611, 0, 0), (27115, 0, 0), (27012,
  0, 0), (27818, 0, 0), (26887, 0, 0), (26908, 0, 0), (26205, 0, 0), (26598, 0, 0)]

theorem chunk2715 : resEqT (outerT3 2 1 1 10 959229606 959193413329237950 959196045192514156
  20681641011 20681641044 gs2715)
    959632894 959597743232897547 959600375644508497 20682061352 20682061381 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
