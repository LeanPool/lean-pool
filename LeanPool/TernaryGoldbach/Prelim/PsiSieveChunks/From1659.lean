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

/-- Prime counts and logarithm checkpoints from `525492035` through `525892653`. -/
def gs1659 : List (ℕ × ℕ × ℕ) := [(12952, 20079870236, 20079870241), (12752, 0, 0), (12108, 0, 0),
  (11507, 0, 0), (12048, 0, 0), (11788, 0, 0), (11807, 0, 0), (11185, 0, 0), (10703, 0, 0), (10262,
  0, 0), (10382, 0, 0), (10040, 0, 0), (10041, 0, 0), (10040, 0, 0), (10000, 0, 0), (9639, 0, 0),
  (9780, 0, 0), (9900, 0, 0), (10121, 0, 0), (10341, 0, 0), (10222, 0, 0), (10040, 0, 0), (9438, 0,
  0), (9218, 0, 0), (9197, 0, 0), (9036, 0, 0), (9238, 0, 0), (9438, 0, 0), (9739, 0, 0), (9720, 0,
  0), (9538, 0, 0), (9659, 0, 0), (9860, 0, 0), (9800, 0, 0), (9960, 0, 0), (10041, 0, 0), (9900, 0,
  0), (9579, 0, 0), (9599, 0, 0)]

theorem chunk1659 : resEqT (outerT3 2 1 1 10 525492035 525459140740736238 525461133608926876
  20079845561 20079845621 gs1659)
    525892653 525856528270437149 525858521529020448 20080607639 20080607696 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
