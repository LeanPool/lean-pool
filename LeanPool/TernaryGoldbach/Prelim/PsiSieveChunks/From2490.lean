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

/-- Prime counts and logarithm checkpoints from `866758540` through `867185929`. -/
def gs2490 : List (ℕ × ℕ × ℕ) := [(26118, 20580301125, 20580301130), (26076, 0, 0), (26076, 0, 0),
  (26323, 0, 0), (26961, 0, 0), (27126, 0, 0), (26817, 0, 0), (25891, 0, 0), (26571, 0, 0), (26652,
  0, 0), (26118, 0, 0), (26879, 0, 0), (26982, 0, 0), (27476, 0, 0), (27168, 0, 0), (28155, 0, 0)]

theorem chunk2490 : resEqT (outerT3 2 1 1 10 866758540 866725776498586058 866728297665328080
  20580270979 20580271014 gs2490)
    867185929 867155332747890070 867157854558381617 20580763944 20580763979 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
