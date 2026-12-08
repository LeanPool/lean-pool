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

/-- Prime counts and logarithm checkpoints from `709557808` through `709963398`. -/
def gs2108 : List (ℕ × ℕ × ℕ) := [(20472, 20380181377, 20380181382), (20216, 0, 0), (19966, 0, 0),
  (20420, 0, 0), (19978, 0, 0), (20276, 0, 0), (21060, 0, 0), (21184, 0, 0), (22298, 0, 0), (21730,
  0, 0), (21920, 0, 0), (22350, 0, 0), (22674, 0, 0), (22510, 0, 0), (22388, 0, 0), (22182, 0, 0),
  (21624, 0, 0), (21472, 0, 0), (20870, 0, 0)]

theorem chunk2108 : resEqT (outerT3 2 1 1 10 709557808 709537891293765377 709540187243432466
  20380152510 20380152549 gs2108)
    709963398 709942891086062136 709945187634828634 20380723953 20380723994 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
