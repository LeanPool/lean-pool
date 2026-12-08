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

/-- Prime counts and logarithm checkpoints from `684024935` through `684438865`. -/
def gs2046 : List (ℕ × ℕ × ℕ) := [(20202, 20343534461, 20343534466), (19836, 0, 0), (20039, 0, 0),
  (20039, 0, 0), (20650, 0, 0), (19917, 0, 0), (19530, 0, 0), (19918, 0, 0), (20039, 0, 0), (19449,
  0, 0), (19897, 0, 0), (20080, 0, 0), (20182, 0, 0), (19897, 0, 0), (19145, 0, 0), (19164, 0, 0),
  (18779, 0, 0), (19185, 0, 0), (19693, 0, 0), (19165, 0, 0), (19124, 0, 0)]

theorem chunk2046 : resEqT (outerT3 2 1 1 10 684024935 683992829860445657 683995083853240125
  20343504907 20343504951 gs2046)
    684438865 684405707139395709 684407961717510274 20344109867 20344109907 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
