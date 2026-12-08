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

/-- Prime counts and logarithm checkpoints from `240573366` through `240978700`. -/
def gs958 : List (ℕ × ℕ × ℕ) := [(13236, 19298590672, 19298590677), (12936, 0, 0), (13308, 0, 0),
  (13684, 0, 0), (13392, 0, 0), (13076, 0, 0), (12840, 0, 0), (12744, 0, 0), (12298, 0, 0), (12128,
  0, 0), (12160, 0, 0), (12300, 0, 0), (12692, 0, 0), (12570, 0, 0), (12736, 0, 0), (12692, 0, 0),
  (12670, 0, 0), (12674, 0, 0), (12078, 0, 0), (11458, 0, 0), (11190, 0, 0), (11288, 0, 0), (10980,
  0, 0), (11514, 0, 0), (11700, 0, 0), (11382, 0, 0), (11688, 0, 0), (11892, 0, 0), (12040, 0, 0),
  (12008, 0, 0), (11968, 0, 0), (11882, 0, 0), (12130, 0, 0)]

theorem chunk958 : resEqT (outerT3 2 1 1 10 240573366 240560475190166648 240561834431483564
  19298535595 19298535720 gs958)
    240978700 240966745825439293 240968106144987832 19300219046 19300219166 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
