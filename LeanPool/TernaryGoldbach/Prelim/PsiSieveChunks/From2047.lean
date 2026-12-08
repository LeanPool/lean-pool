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

/-- Prime counts and logarithm checkpoints from `684438865` through `684839136`. -/
def gs2047 : List (ℕ × ℕ × ℕ) := [(19165, 20344137883, 20344137888), (19063, 0, 0), (19470, 0, 0),
  (19654, 0, 0), (19510, 0, 0), (19735, 0, 0), (19633, 0, 0), (19918, 0, 0), (20304, 0, 0), (20284,
  0, 0), (20549, 0, 0), (20589, 0, 0), (20183, 0, 0), (20711, 0, 0), (20305, 0, 0), (20182, 0, 0),
  (19654, 0, 0), (20793, 0, 0), (20366, 0, 0), (20203, 0, 0)]

theorem chunk2047 : resEqT (outerT3 2 1 1 10 684438865 684405707139395709 684407961717510274
  20344109867 20344109907 gs2047)
    684839136 684806735693714210 684808990848710186 20344694512 20344694553 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
