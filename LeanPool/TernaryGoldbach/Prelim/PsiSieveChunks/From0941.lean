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

/-- Prime counts and logarithm checkpoints from `234103800` through `234383703`. -/
def gs941 : List (ℕ × ℕ × ℕ) := [(6823, 19271304307, 19271304312), (6880, 0, 0), (6861, 0, 0),
  (6919, 0, 0), (6764, 0, 0), (6900, 0, 0), (6688, 0, 0), (6957, 0, 0), (7150, 0, 0), (7228, 0, 0),
  (7169, 0, 0), (7073, 0, 0), (6958, 0, 0), (6745, 0, 0), (6784, 0, 0), (7247, 0, 0), (7536, 0, 0),
  (7651, 0, 0), (7497, 0, 0), (7459, 0, 0), (7786, 0, 0), (7941, 0, 0), (7458, 0, 0), (7151, 0, 0),
  (7420, 0, 0), (7150, 0, 0), (7344, 0, 0), (6996, 0, 0), (6842, 0, 0), (6958, 0, 0), (6899, 0, 0),
  (6862, 0, 0), (6765, 0, 0), (6688, 0, 0), (6437, 0, 0), (6515, 0, 0), (6553, 0, 0), (6302, 0, 0),
  (6206, 0, 0), (6341, 0, 0)]

theorem chunk941 : resEqT (outerT3 2 1 1 10 234103800 234080022172130415 234081364419412718
  19271275128 19271275205 gs941)
    234383703 234359521901086456 234360864583472399 19272470045 19272470125 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
