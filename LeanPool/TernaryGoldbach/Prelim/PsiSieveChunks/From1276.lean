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

/-- Prime counts and logarithm checkpoints from `370218808` through `370622192`. -/
def gs1276 : List (ℕ × ℕ × ℕ) := [(12766, 19729639241, 19729639246), (12667, 0, 0), (13042, 0, 0),
  (12490, 0, 0), (12509, 0, 0), (12568, 0, 0), (12668, 0, 0), (11957, 0, 0), (12095, 0, 0), (11957,
  0, 0), (11601, 0, 0), (11543, 0, 0), (11858, 0, 0), (11602, 0, 0), (11484, 0, 0), (11246, 0, 0),
  (11622, 0, 0), (10990, 0, 0), (10773, 0, 0), (10892, 0, 0), (11326, 0, 0), (11030, 0, 0), (11168,
  0, 0), (11246, 0, 0), (11070, 0, 0), (11483, 0, 0), (11149, 0, 0), (11325, 0, 0), (11287, 0, 0),
  (11050, 0, 0), (10872, 0, 0), (10517, 0, 0), (10635, 0, 0), (10438, 0, 0), (10458, 0, 0)]

theorem chunk1276 : resEqT (outerT3 2 1 1 10 370218808 370193092491545010 370194777341943269
  19729604724 19729604795 gs1276)
    370622192 370593732580060944 370595418065236738 19730693715 19730693786 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
