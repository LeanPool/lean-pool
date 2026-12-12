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

/-- Prime counts and logarithm checkpoints from `919712355` through `920128512`. -/
def gs2619 : List (ℕ × ℕ × ℕ) := [(28917, 20639602960, 20639602965), (28896, 0, 0), (29454, 0, 0),
  (29433, 0, 0), (29887, 0, 0), (30342, 0, 0), (30011, 0, 0), (29403, 0, 0), (29992, 0, 0), (29852,
  0, 0), (30088, 0, 0), (29846, 0, 0), (30042, 0, 0), (29994, 0, 0)]

theorem chunk2619 : resEqT (outerT3 2 1 1 10 919712355 919680619110289742 919683203474256816
  20639571506 20639571537 gs2619)
    920128512 920098946194021122 920101531213341377 20640023888 20640023920 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
