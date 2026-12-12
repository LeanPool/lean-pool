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

/-- Prime counts and logarithm checkpoints from `869632506` through `870038026`. -/
def gs2497 : List (ℕ × ℕ × ℕ) := [(27953, 20583613414, 20583613419), (29168, 0, 0), (28530, 0, 0),
  (29013, 0, 0), (28796, 0, 0), (29334, 0, 0), (29278, 0, 0), (29610, 0, 0), (29124, 0, 0), (28316,
  0, 0), (29212, 0, 0), (29202, 0, 0), (29190, 0, 0), (28794, 0, 0)]

theorem chunk2497 : resEqT (outerT3 2 1 1 10 869632506 869601480733563576 869604006486617810
  20583581258 20583581290 gs2497)
    870038026 870009636844042053 870012163257784000 20584047460 20584047494 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
