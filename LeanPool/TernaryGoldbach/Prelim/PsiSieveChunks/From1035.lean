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

/-- Prime counts and logarithm checkpoints from `271922076` through `272333259`. -/
def gs1035 : List (ℕ × ℕ × ℕ) := [(12819, 19421073236, 19421073241), (12877, 0, 0), (12799, 0, 0),
  (12450, 0, 0), (12178, 0, 0), (12333, 0, 0), (12353, 0, 0), (12333, 0, 0), (12022, 0, 0), (12314,
  0, 0), (11770, 0, 0), (11868, 0, 0), (11576, 0, 0), (11090, 0, 0), (11052, 0, 0), (11304, 0, 0),
  (11595, 0, 0), (11363, 0, 0), (11168, 0, 0), (11207, 0, 0), (11071, 0, 0), (10605, 0, 0), (10955,
  0, 0), (11051, 0, 0), (11460, 0, 0), (11848, 0, 0), (12023, 0, 0), (11674, 0, 0), (12062, 0, 0),
  (11751, 0, 0), (11829, 0, 0), (11654, 0, 0), (11712, 0, 0), (11285, 0, 0), (11732, 0, 0)]

theorem chunk1035 : resEqT (outerT3 2 1 1 10 271922076 271901915357700183 271903366048145827
  19421026046 19421026151 gs1035)
    272333259 272311733948828243 272313185553060688 19422537039 19422537140 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
