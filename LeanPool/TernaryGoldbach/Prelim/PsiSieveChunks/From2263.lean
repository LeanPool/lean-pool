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

/-- Prime counts and logarithm checkpoints from `773075664` through `773481235`. -/
def gs2263 : List (ℕ × ℕ × ℕ) := [(17274, 20465909827, 20465909832), (17888, 0, 0), (17335, 0, 0),
  (17806, 0, 0), (18072, 0, 0), (18502, 0, 0), (18052, 0, 0), (18113, 0, 0), (17560, 0, 0), (17561,
  0, 0), (17683, 0, 0), (17049, 0, 0), (17233, 0, 0), (16681, 0, 0), (16353, 0, 0), (15800, 0, 0),
  (15739, 0, 0), (15842, 0, 0), (16333, 0, 0), (15514, 0, 0), (15636, 0, 0), (16047, 0, 0), (15636,
  0, 0), (15862, 0, 0)]

theorem chunk2263 : resEqT (outerT3 2 1 1 10 773075664 773037330101978848 773039714680656267
  20465887467 20465887503 gs2263)
    773481235 773441679599295082 773444064611461378 20466411948 20466411988 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
