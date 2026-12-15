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

/-- Prime counts and logarithm checkpoints from `514799765` through `515095215`. -/
def gs1631 : List (ℕ × ℕ × ℕ) := [(7703, 20059303538, 20059303543), (7744, 0, 0), (8044, 0, 0),
  (7683, 0, 0), (7743, 0, 0), (7763, 0, 0), (7844, 0, 0), (8164, 0, 0), (8185, 0, 0), (8024, 0, 0),
  (7844, 0, 0), (7402, 0, 0), (7482, 0, 0), (7463, 0, 0), (7583, 0, 0), (7442, 0, 0), (8004, 0, 0),
  (7804, 0, 0), (7603, 0, 0), (7322, 0, 0), (7482, 0, 0), (7503, 0, 0), (7904, 0, 0), (7402, 0, 0),
  (7061, 0, 0), (7322, 0, 0), (7062, 0, 0), (7262, 0, 0), (6981, 0, 0), (7041, 0, 0), (7122, 0, 0),
  (6860, 0, 0), (7021, 0, 0), (6721, 0, 0), (6961, 0, 0), (6700, 0, 0), (6460, 0, 0), (6680, 0, 0),
  (6780, 0, 0), (6279, 0, 0)]

theorem chunk1631 : resEqT (outerT3 2 1 1 10 514799765 514762090408425512 514764071807199856
  20059288549 20059288602 gs1631)
    515095215 515056143608536695 515058125218789300 20059862297 20059862351 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
