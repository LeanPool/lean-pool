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

/-- Prime counts and logarithm checkpoints from `758204162` through `758606486`. -/
def gs2226 : List (ℕ × ℕ × ℕ) := [(17809, 20446486736, 20446486741), (17871, 0, 0), (17851, 0, 0),
  (16460, 0, 0), (16521, 0, 0), (17012, 0, 0), (17053, 0, 0), (17135, 0, 0), (16747, 0, 0), (16460,
  0, 0), (16705, 0, 0), (16440, 0, 0), (16133, 0, 0), (16092, 0, 0), (16276, 0, 0), (16277, 0, 0),
  (16215, 0, 0), (16112, 0, 0), (16256, 0, 0), (16460, 0, 0), (16726, 0, 0), (17258, 0, 0), (17238,
  0, 0), (17217, 0, 0)]

theorem chunk2226 : resEqT (outerT3 2 1 1 10 758204162 758166900808375898 758169271227513598
  20446463233 20446463268 gs2226)
    758606486 758568944636941275 758571315491436965 20446993719 20446993757 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
