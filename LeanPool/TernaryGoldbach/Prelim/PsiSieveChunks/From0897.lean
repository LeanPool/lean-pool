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

/-- Prime counts and logarithm checkpoints from `217339461` through `217741913`. -/
def gs897 : List (ℕ × ℕ × ℕ) := [(11865, 19197025614, 19197025619), (12171, 0, 0), (12345, 0, 0),
  (12959, 0, 0), (12709, 0, 0), (12748, 0, 0), (12613, 0, 0), (12691, 0, 0), (12767, 0, 0), (12575,
  0, 0), (12729, 0, 0), (12460, 0, 0), (12114, 0, 0), (12000, 0, 0), (11519, 0, 0), (11308, 0, 0),
  (11194, 0, 0), (11020, 0, 0), (11135, 0, 0), (11117, 0, 0), (11481, 0, 0), (11212, 0, 0), (11462,
  0, 0), (10963, 0, 0), (11098, 0, 0), (10771, 0, 0), (10387, 0, 0), (9888, 0, 0), (10118, 0, 0),
  (10329, 0, 0), (10330, 0, 0), (10406, 0, 0), (10829, 0, 0), (10829, 0, 0), (10310, 0, 0)]

theorem chunk897 : resEqT (outerT3 2 1 1 10 217339461 217321841297798320 217323142671294967
  19196970961 19196971094 gs897)
    217741913 217722807964083099 217724110449762889 19198820965 19198821101 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
