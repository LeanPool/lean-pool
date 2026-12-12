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

/-- Prime counts and logarithm checkpoints from `511682610` through `512084882`. -/
def gs1623 : List (ℕ × ℕ × ℕ) := [(10308, 20053235231, 20053235236), (9926, 0, 0), (9646, 0, 0),
  (9285, 0, 0), (9406, 0, 0), (9245, 0, 0), (9265, 0, 0), (9506, 0, 0), (9646, 0, 0), (9766, 0, 0),
  (9566, 0, 0), (9586, 0, 0), (9847, 0, 0), (10007, 0, 0), (10007, 0, 0), (10388, 0, 0), (10228, 0,
  0), (10689, 0, 0), (10588, 0, 0), (10810, 0, 0), (11431, 0, 0), (11631, 0, 0), (11311, 0, 0),
  (11411, 0, 0), (11531, 0, 0), (11492, 0, 0), (11651, 0, 0), (11873, 0, 0), (12554, 0, 0), (12073,
  0, 0), (12133, 0, 0), (12394, 0, 0), (12494, 0, 0), (12554, 0, 0), (12554, 0, 0), (12795, 0, 0),
  (12675, 0, 0)]

theorem chunk1623 : resEqT (outerT3 2 1 1 10 511682610 511647677231041747 511649655285919989
  20053215059 20053215120 gs1623)
    512084882 512052619545613965 512054598035061282 20054000925 20054000982 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
