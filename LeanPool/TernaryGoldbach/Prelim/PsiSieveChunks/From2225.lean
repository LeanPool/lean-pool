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

/-- Prime counts and logarithm checkpoints from `757789212` through `758204162`. -/
def gs2225 : List (ℕ × ℕ × ℕ) := [(19179, 20445941127, 20445941132), (18914, 0, 0), (18729, 0, 0),
  (18852, 0, 0), (19117, 0, 0), (18893, 0, 0), (19077, 0, 0), (18995, 0, 0), (19527, 0, 0), (19322,
  0, 0), (19752, 0, 0), (19956, 0, 0), (19833, 0, 0), (19568, 0, 0), (19629, 0, 0), (18587, 0, 0),
  (18382, 0, 0), (17564, 0, 0), (17850, 0, 0), (17646, 0, 0), (17625, 0, 0), (17953, 0, 0)]

theorem chunk2225 : resEqT (outerT3 2 1 1 10 757789212 757753335994083738 757755705908807388
  20445915801 20445915842 gs2225)
    758204162 758166900808375898 758169271227513598 20446463233 20446463268 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
