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

/-- Prime counts and logarithm checkpoints from `946548825` through `946954313`. -/
def gs2684 : List (ℕ × ℕ × ℕ) := [(21041, 20668355338, 20668355343), (20813, 0, 0), (21352, 0, 0),
  (20937, 0, 0), (20855, 0, 0), (20752, 0, 0), (20731, 0, 0), (20504, 0, 0), (19284, 0, 0), (19512,
  0, 0), (19222, 0, 0), (19223, 0, 0), (18995, 0, 0), (18396, 0, 0), (17920, 0, 0), (17693, 0, 0),
  (17507, 0, 0), (17631, 0, 0), (17610, 0, 0), (17693, 0, 0), (17817, 0, 0)]

theorem chunk2684 : resEqT (outerT3 2 1 1 10 946548825 946508334151741925 946510952149342154
  20668333095 20668333130 gs2684)
    946954313 946911225952312568 946913844349678107 20668761391 20668761422 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
