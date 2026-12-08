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

/-- Prime counts and logarithm checkpoints from `926778726` through `927190324`. -/
def gs2636 : List (ℕ × ℕ × ℕ) := [(29299, 20647257007, 20647257012), (29506, 0, 0), (29774, 0, 0),
  (30208, 0, 0), (29506, 0, 0), (29878, 0, 0), (29609, 0, 0), (29795, 0, 0), (29878, 0, 0), (28907,
  0, 0), (29073, 0, 0), (28763, 0, 0), (28660, 0, 0), (28742, 0, 0)]

theorem chunk2636 : resEqT (outerT3 2 1 1 10 926778726 926747139267524310 926749734386861740
  20647225379 20647225410 gs2636)
    927190324 927158518689404560 927161114441115120 20647669400 20647669430 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
