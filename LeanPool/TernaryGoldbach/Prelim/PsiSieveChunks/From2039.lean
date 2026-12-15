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

/-- Prime counts and logarithm checkpoints from `681163568` through `681573670`. -/
def gs2039 : List (ℕ × ℕ × ℕ) := [(22517, 20339346077, 20339346082), (22557, 0, 0), (23005, 0, 0),
  (22597, 0, 0), (21948, 0, 0), (22048, 0, 0), (22009, 0, 0), (21296, 0, 0), (21174, 0, 0), (21520,
  0, 0), (20890, 0, 0), (20625, 0, 0), (20707, 0, 0), (20930, 0, 0), (20340, 0, 0), (20951, 0, 0),
  (21032, 0, 0), (21846, 0, 0), (22110, 0, 0)]

theorem chunk2039 : resEqT (outerT3 2 1 1 10 681163568 681133886977507759 681136136927508066
  20339313002 20339313043 gs2039)
    681573670 681544360439547618 681546611029970639 20339914882 20339914923 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
