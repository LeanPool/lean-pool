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

/-- Prime counts and logarithm checkpoints from `724831060` through `725253520`. -/
def gs2145 : List (ℕ × ℕ × ℕ) := [(20408, 20401477318, 20401477323), (20494, 0, 0), (20208, 0, 0),
  (20546, 0, 0), (20896, 0, 0), (20436, 0, 0), (20570, 0, 0), (21838, 0, 0), (22010, 0, 0), (22372,
  0, 0), (23678, 0, 0), (23260, 0, 0), (22976, 0, 0), (23368, 0, 0), (23700, 0, 0), (24426, 0, 0),
  (23942, 0, 0), (23682, 0, 0), (23650, 0, 0)]

theorem chunk2145 : resEqT (outerT3 2 1 1 10 724831060 724810212166106767 724812533697101729
  20401449146 20401449184 gs2145)
    725253520 725230222476261141 725232544641560381 20402031815 20402031856 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
