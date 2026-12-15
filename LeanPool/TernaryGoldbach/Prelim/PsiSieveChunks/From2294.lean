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

/-- Prime counts and logarithm checkpoints from `785720731` through `786141658`. -/
def gs2294 : List (ℕ × ℕ × ℕ) := [(20114, 20482137580, 20482137585), (20360, 0, 0), (20094, 0, 0),
  (20482, 0, 0), (21098, 0, 0), (20749, 0, 0), (20606, 0, 0), (21405, 0, 0), (21486, 0, 0), (20914,
  0, 0), (21179, 0, 0), (21364, 0, 0), (21528, 0, 0), (21200, 0, 0), (21917, 0, 0), (21671, 0, 0),
  (21098, 0, 0), (21139, 0, 0), (21343, 0, 0), (21180, 0, 0)]

theorem chunk2294 : resEqT (outerT3 2 1 1 10 785720731 785684784058412971 785687181011122694
  20482111965 20482112004 gs2294)
    786141658 786107376238045477 786109773743858088 20482647543 20482647580 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
