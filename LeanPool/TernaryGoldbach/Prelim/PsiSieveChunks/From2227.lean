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

/-- Prime counts and logarithm checkpoints from `758606486` through `759008125`. -/
def gs2227 : List (ℕ × ℕ × ℕ) := [(17544, 20447016861, 20447016866), (17278, 0, 0), (16665, 0, 0),
  (15888, 0, 0), (15868, 0, 0), (16215, 0, 0), (16215, 0, 0), (16072, 0, 0), (15438, 0, 0), (15070,
  0, 0), (14436, 0, 0), (14641, 0, 0), (14702, 0, 0), (14477, 0, 0), (13966, 0, 0), (13946, 0, 0),
  (14191, 0, 0), (14027, 0, 0), (14048, 0, 0), (13843, 0, 0), (13905, 0, 0), (13516, 0, 0), (13046,
  0, 0), (13169, 0, 0), (13884, 0, 0), (14968, 0, 0), (14621, 0, 0)]

theorem chunk2227 : resEqT (outerT3 2 1 1 10 758606486 758568944636941275 758571315491436965
  20446993719 20446993757 gs2227)
    759008125 758967502434097472 758969873673252049 20447523021 20447523060 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
