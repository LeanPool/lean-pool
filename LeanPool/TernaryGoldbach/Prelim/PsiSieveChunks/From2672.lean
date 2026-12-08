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

/-- Prime counts and logarithm checkpoints from `941614482` through `942030717`. -/
def gs2672 : List (ℕ × ℕ × ℕ) := [(22400, 20663130280, 20663130285), (22193, 0, 0), (22709, 0, 0),
  (22503, 0, 0), (21863, 0, 0), (21469, 0, 0), (21883, 0, 0), (22049, 0, 0), (21594, 0, 0), (21263,
  0, 0), (20209, 0, 0), (20024, 0, 0), (19879, 0, 0), (20498, 0, 0), (20375, 0, 0), (19900, 0, 0),
  (19610, 0, 0), (18825, 0, 0), (18515, 0, 0), (18474, 0, 0)]

theorem chunk2672 : resEqT (outerT3 2 1 1 10 941614482 941575510918116510 941578123959486864
  20663106476 20663106513 gs2672)
    942030717 941988384640938762 941990998125917857 20663548423 20663548457 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
