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

/-- Prime counts and logarithm checkpoints from `978818483` through `979226967`. -/
def gs2762 : List (ℕ × ℕ × ℕ) := [(23021, 20701880289, 20701880294), (22835, 0, 0), (22731, 0, 0),
  (22173, 0, 0), (22731, 0, 0), (23187, 0, 0), (22586, 0, 0), (22711, 0, 0), (22856, 0, 0), (21903,
  0, 0), (21490, 0, 0), (21324, 0, 0), (22048, 0, 0), (22401, 0, 0), (22773, 0, 0), (23663, 0, 0),
  (23746, 0, 0), (24305, 0, 0)]

theorem chunk2762 : resEqT (outerT3 2 1 1 10 978818483 978778932111913723 978781591695627457
  20701856757 20701856789 gs2762)
    979226967 979188398049562970 979191058092492597 20702273995 20702274023 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
