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

/-- Prime counts and logarithm checkpoints from `733949812` through `734367399`. -/
def gs2167 : List (ℕ × ℕ × ℕ) := [(23150, 20413982747, 20413982752), (23947, 0, 0), (24150, 0, 0),
  (23743, 0, 0), (23313, 0, 0), (23396, 0, 0), (23252, 0, 0), (22110, 0, 0), (22538, 0, 0), (22803,
  0, 0), (22497, 0, 0), (23212, 0, 0), (23049, 0, 0), (23559, 0, 0), (24253, 0, 0), (23212, 0, 0),
  (22681, 0, 0), (22722, 0, 0)]

theorem chunk2167 : resEqT (outerT3 2 1 1 10 733949812 733918779571873013 733921115963419043
  20413951190 20413951228 gs2167)
    734367399 734335597100465651 734337934137898789 20414519986 20414520024 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
