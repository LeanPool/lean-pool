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

/-- Prime counts and logarithm checkpoints from `739295300` through `739712117`. -/
def gs2180 : List (ℕ × ℕ × ℕ) := [(22260, 20421238100, 20421238105), (22198, 0, 0), (22056, 0, 0),
  (22240, 0, 0), (23015, 0, 0), (23261, 0, 0), (23690, 0, 0), (23812, 0, 0), (23486, 0, 0), (23260,
  0, 0), (23180, 0, 0), (23404, 0, 0), (23669, 0, 0), (23261, 0, 0), (23118, 0, 0), (23690, 0, 0),
  (23323, 0, 0), (23894, 0, 0)]

theorem chunk2180 : resEqT (outerT3 2 1 1 10 739295300 739263180347284757 739265524698441325
  20421207975 20421208013 gs2180)
    739712117 739681269179614801 739683614172544118 20421771621 20421771657 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
