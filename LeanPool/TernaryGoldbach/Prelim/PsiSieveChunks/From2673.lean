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

/-- Prime counts and logarithm checkpoints from `942030717` through `942448510`. -/
def gs2673 : List (ℕ × ℕ × ℕ) := [(19052, 20663568662, 20663568667), (18949, 0, 0), (19363, 0, 0),
  (18907, 0, 0), (17896, 0, 0), (18184, 0, 0), (18619, 0, 0), (19755, 0, 0), (19631, 0, 0), (19011,
  0, 0), (19425, 0, 0), (19342, 0, 0), (19073, 0, 0), (18743, 0, 0), (19011, 0, 0), (19197, 0, 0),
  (19032, 0, 0), (18867, 0, 0), (19198, 0, 0), (18970, 0, 0), (18722, 0, 0), (18846, 0, 0)]

theorem chunk2673 : resEqT (outerT3 2 1 1 10 942030717 941988384640938762 941990998125917857
  20663548423 20663548457 gs2673)
    942448510 942405627279936182 942408241172365081 20663991827 20663991863 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
