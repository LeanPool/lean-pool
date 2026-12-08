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

/-- Prime counts and logarithm checkpoints from `822894406` through `823300630`. -/
def gs2384 : List (ℕ × ℕ × ℕ) := [(26586, 20528370752, 20528370757), (26474, 0, 0), (26514, 0, 0),
  (26508, 0, 0), (26668, 0, 0), (27102, 0, 0), (27164, 0, 0), (27300, 0, 0), (27196, 0, 0), (27494,
  0, 0), (27510, 0, 0), (27360, 0, 0), (27064, 0, 0), (27342, 0, 0), (27942, 0, 0)]

theorem chunk2384 : resEqT (outerT3 2 1 1 10 822894406 822867756110947915 822870209921414437
  20528338430 20528338465 gs2384)
    823300630 823273092690629155 823275547151255725 20528831959 20528831995 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
