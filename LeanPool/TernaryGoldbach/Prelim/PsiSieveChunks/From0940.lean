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

/-- Prime counts and logarithm checkpoints from `233833589` through `234103800`. -/
def gs940 : List (ℕ × ℕ × ℕ) := [(7804, 19270153633, 19270153638), (7362, 0, 0), (7208, 0, 0),
  (7342, 0, 0), (7535, 0, 0), (7381, 0, 0), (7227, 0, 0), (6726, 0, 0), (6552, 0, 0), (6032, 0, 0),
  (6321, 0, 0), (6071, 0, 0), (6687, 0, 0), (6668, 0, 0), (6687, 0, 0), (6726, 0, 0), (6572, 0, 0),
  (6109, 0, 0), (6302, 0, 0), (6476, 0, 0), (6147, 0, 0), (6360, 0, 0), (6379, 0, 0), (6514, 0, 0),
  (6687, 0, 0), (6977, 0, 0), (6687, 0, 0), (6919, 0, 0), (6976, 0, 0), (6726, 0, 0), (6495, 0, 0),
  (6611, 0, 0), (6783, 0, 0), (6669, 0, 0), (6745, 0, 0), (6822, 0, 0), (6726, 0, 0), (7073, 0, 0),
  (6977, 0, 0), (7150, 0, 0)]

theorem chunk940 : resEqT (outerT3 2 1 1 10 233833589 233810810693125281 233812152535451838
  19270120210 19270120312 gs940)
    234103800 234080022172130415 234081364419412718 19271275128 19271275205 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
