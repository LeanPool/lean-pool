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

/-- Prime counts and logarithm checkpoints from `216938008` through `217339461`. -/
def gs896 : List (ℕ × ℕ × ℕ) := [(11575, 19195175546, 19195175551), (11230, 0, 0), (10865, 0, 0),
  (10846, 0, 0), (11077, 0, 0), (10980, 0, 0), (10866, 0, 0), (11019, 0, 0), (10711, 0, 0), (10405,
  0, 0), (10462, 0, 0), (10539, 0, 0), (10386, 0, 0), (10750, 0, 0), (10156, 0, 0), (10213, 0, 0),
  (10308, 0, 0), (10693, 0, 0), (10232, 0, 0), (10712, 0, 0), (10924, 0, 0), (10635, 0, 0), (10597,
  0, 0), (10674, 0, 0), (10770, 0, 0), (10885, 0, 0), (11019, 0, 0), (11020, 0, 0), (11192, 0, 0),
  (11020, 0, 0), (11115, 0, 0), (11192, 0, 0), (11481, 0, 0), (11212, 0, 0), (11269, 0, 0), (10943,
  0, 0), (11480, 0, 0)]

theorem chunk896 : resEqT (outerT3 2 1 1 10 216938008 216920126066346427 216921426391823236
  19195122124 19195122263 gs896)
    217339461 217321841297798320 217323142671294967 19196970961 19196971094 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
