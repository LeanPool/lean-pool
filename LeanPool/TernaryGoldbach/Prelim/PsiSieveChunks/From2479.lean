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

/-- Prime counts and logarithm checkpoints from `862245057` through `862657132`. -/
def gs2479 : List (ℕ × ℕ × ℕ) := [(25720, 20575079903, 20575079908), (24917, 0, 0), (24712, 0, 0),
  (25760, 0, 0), (26893, 0, 0), (26852, 0, 0), (26748, 0, 0), (26420, 0, 0), (26399, 0, 0), (26028,
  0, 0), (25350, 0, 0), (25185, 0, 0), (25123, 0, 0), (25412, 0, 0), (25021, 0, 0), (25535, 0, 0)]

theorem chunk2479 : resEqT (outerT3 2 1 1 10 862245057 862212049266751414 862214563632249008
  20575050062 20575050094 gs2479)
    862657132 862624007401350732 862626522365440210 20575527856 20575527889 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
