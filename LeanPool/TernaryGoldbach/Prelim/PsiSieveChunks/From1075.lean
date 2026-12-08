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

/-- Prime counts and logarithm checkpoints from `288230893` through `288640677`. -/
def gs1075 : List (ℕ × ℕ × ℕ) := [(12759, 19479316692, 19479316697), (12779, 0, 0), (12254, 0, 0),
  (11980, 0, 0), (12098, 0, 0), (11883, 0, 0), (12019, 0, 0), (11845, 0, 0), (12117, 0, 0), (11766,
  0, 0), (11844, 0, 0), (11962, 0, 0), (12311, 0, 0), (12449, 0, 0), (12468, 0, 0), (12292, 0, 0),
  (12663, 0, 0), (12974, 0, 0), (12975, 0, 0), (13325, 0, 0), (13013, 0, 0), (13442, 0, 0), (13092,
  0, 0), (13539, 0, 0), (14046, 0, 0), (14085, 0, 0), (13832, 0, 0), (13754, 0, 0), (13482, 0, 0),
  (13286, 0, 0), (13423, 0, 0), (14027, 0, 0)]

theorem chunk1075 : resEqT (outerT3 2 1 1 10 288230893 288209698084014429 288211192785616290
  19479272380 19479272479 gs1075)
    288640677 288621192827649779 288622688471178943 19480693090 19480693190 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
