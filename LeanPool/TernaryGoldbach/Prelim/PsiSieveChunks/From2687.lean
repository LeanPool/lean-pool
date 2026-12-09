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

/-- Prime counts and logarithm checkpoints from `947767857` through `948170972`. -/
def gs2687 : List (ℕ × ℕ × ℕ) := [(24432, 20669645929, 20669645934), (24225, 0, 0), (24185, 0, 0),
  (24287, 0, 0), (23813, 0, 0), (23667, 0, 0), (23192, 0, 0), (23751, 0, 0), (23481, 0, 0), (23151,
  0, 0), (23399, 0, 0), (23544, 0, 0), (24061, 0, 0), (23791, 0, 0), (23730, 0, 0), (23027, 0, 0),
  (23379, 0, 0)]

theorem chunk2687 : resEqT (outerT3 2 1 1 10 947767857 947730717574583609 947733336872551611
  20669620138 20669620170 gs2687)
    948170972 948133055633405696 948135675418724761 20670045377 20670045409 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
