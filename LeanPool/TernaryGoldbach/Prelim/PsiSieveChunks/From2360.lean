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

/-- Prime counts and logarithm checkpoints from `812932959` through `813344602`. -/
def gs2360 : List (ℕ × ℕ × ℕ) := [(28333, 20516194053, 20516194058), (27908, 0, 0), (28050, 0, 0),
  (27970, 0, 0), (27902, 0, 0), (27244, 0, 0), (27236, 0, 0), (27150, 0, 0), (27508, 0, 0), (27168,
  0, 0), (26628, 0, 0), (27066, 0, 0), (27198, 0, 0), (26868, 0, 0), (27414, 0, 0)]

theorem chunk2360 : resEqT (outerT3 2 1 1 10 812932959 812904679252865195 812907117594272950
  20516159186 20516159221 gs2360)
    813344602 813317592214086218 813320031235306167 20516665426 20516665460 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
