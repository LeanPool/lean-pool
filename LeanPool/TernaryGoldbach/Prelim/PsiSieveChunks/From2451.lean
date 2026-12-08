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

/-- Prime counts and logarithm checkpoints from `850675002` through `851093722`. -/
def gs2451 : List (ℕ × ℕ × ℕ) := [(26826, 20561572244, 20561572249), (26194, 0, 0), (25824, 0, 0),
  (26240, 0, 0), (25420, 0, 0), (25730, 0, 0), (25290, 0, 0), (25482, 0, 0), (26820, 0, 0), (27130,
  0, 0), (26808, 0, 0), (26546, 0, 0), (26466, 0, 0), (26230, 0, 0), (25410, 0, 0), (26304, 0, 0)]

theorem chunk2451 : resEqT (outerT3 2 1 1 10 850675002 850648329497917588 850650826510630038
  20561540696 20561540729 gs2451)
    851093722 851067830746184633 851070328386941799 20562032797 20562032830 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
