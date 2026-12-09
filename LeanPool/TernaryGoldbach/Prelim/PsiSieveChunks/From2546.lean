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

/-- Prime counts and logarithm checkpoints from `889836472` through `890249135`. -/
def gs2546 : List (ℕ × ℕ × ℕ) := [(19041, 20606569660, 20606569665), (19391, 0, 0), (18382, 0, 0),
  (18052, 0, 0), (18546, 0, 0), (18794, 0, 0), (18959, 0, 0), (18691, 0, 0), (19412, 0, 0), (19371,
  0, 0), (19968, 0, 0), (20484, 0, 0), (20422, 0, 0), (20381, 0, 0), (20360, 0, 0), (20175, 0, 0),
  (20031, 0, 0), (19907, 0, 0), (20463, 0, 0), (21143, 0, 0), (20690, 0, 0)]

theorem chunk2546 : resEqT (outerT3 2 1 1 10 889836472 889795852869247445 889798406123067362
  20606548248 20606548282 gs2546)
    890249135 890210440461756413 890212994160906636 20607011892 20607011927 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
