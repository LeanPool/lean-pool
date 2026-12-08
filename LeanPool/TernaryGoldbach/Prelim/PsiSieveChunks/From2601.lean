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

/-- Prime counts and logarithm checkpoints from `912227178` through `912648468`. -/
def gs2601 : List (ℕ × ℕ × ℕ) := [(26945, 20631429150, 20631429155), (26863, 0, 0), (25997, 0, 0),
  (26739, 0, 0), (27111, 0, 0), (26636, 0, 0), (26058, 0, 0), (25976, 0, 0), (25584, 0, 0), (25584,
  0, 0), (26142, 0, 0), (25666, 0, 0), (25832, 0, 0), (26410, 0, 0), (26265, 0, 0), (27482, 0, 0)]

theorem chunk2601 : resEqT (outerT3 2 1 1 10 912227178 912193717534584144 912196290991728664
  20631399600 20631399632 gs2601)
    912648468 912615943580498979 912618517628814229 20631861317 20631861352 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
