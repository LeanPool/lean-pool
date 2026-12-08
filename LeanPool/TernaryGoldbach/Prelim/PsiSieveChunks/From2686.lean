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

/-- Prime counts and logarithm checkpoints from `947363427` through `947767857`. -/
def gs2686 : List (ℕ × ℕ × ℕ) := [(22530, 20669217123, 20669217128), (22116, 0, 0), (22262, 0, 0),
  (23026, 0, 0), (22427, 0, 0), (22158, 0, 0), (21828, 0, 0), (21311, 0, 0), (21786, 0, 0), (22220,
  0, 0), (22117, 0, 0), (22179, 0, 0), (22241, 0, 0), (22613, 0, 0), (22634, 0, 0), (23440, 0, 0),
  (23440, 0, 0), (24102, 0, 0)]

theorem chunk2686 : resEqT (outerT3 2 1 1 10 947363427 947324398590466721 947327017421537800
  20669193329 20669193361 gs2686)
    947767857 947730717574583609 947733336872551611 20669620138 20669620170 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
