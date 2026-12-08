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

/-- Prime counts and logarithm checkpoints from `204047570` through `204451266`. -/
def gs864 : List (ℕ × ℕ × ℕ) := [(11443, 19133919787, 19133919792), (11328, 0, 0), (11520, 0, 0),
  (11577, 0, 0), (11691, 0, 0), (11788, 0, 0), (11156, 0, 0), (11137, 0, 0), (10945, 0, 0), (10907,
  0, 0), (11023, 0, 0), (11022, 0, 0), (11156, 0, 0), (11309, 0, 0), (11061, 0, 0), (10984, 0, 0),
  (10429, 0, 0), (9913, 0, 0), (10735, 0, 0), (10678, 0, 0), (10353, 0, 0), (10620, 0, 0), (10372,
  0, 0), (10009, 0, 0), (9740, 0, 0), (9989, 0, 0), (10162, 0, 0), (10142, 0, 0), (10276, 0, 0),
  (10277, 0, 0), (9721, 0, 0), (9932, 0, 0), (10105, 0, 0), (10027, 0, 0), (10239, 0, 0), (9817, 0,
  0), (10066, 0, 0), (10047, 0, 0)]

theorem chunk864 : resEqT (outerT3 2 1 1 10 204047570 204030444638244703 204031707564409368
  19133863640 19133863783 gs864)
    204451266 204433117951025826 204434381976377387 19135840128 19135840269 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
