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

/-- Prime counts and logarithm checkpoints from `733531583` through `733949812`. -/
def gs2166 : List (ℕ × ℕ × ℕ) := [(25211, 20413415579, 20413415584), (24538, 0, 0), (25232, 0, 0),
  (25334, 0, 0), (24374, 0, 0), (23150, 0, 0), (22272, 0, 0), (22660, 0, 0), (22517, 0, 0), (23170,
  0, 0), (23130, 0, 0), (22640, 0, 0), (22435, 0, 0), (22477, 0, 0), (22537, 0, 0), (21640, 0, 0),
  (22007, 0, 0), (22905, 0, 0)]

theorem chunk2166 : resEqT (outerT3 2 1 1 10 733531583 733502626868954430 733504962613305902
  20413381193 20413381233 gs2166)
    733949812 733918779571873013 733921115963419043 20413951190 20413951228 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
