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

/-- Prime counts and logarithm checkpoints from `817078018` through `817486036`. -/
def gs2370 : List (ℕ × ℕ × ℕ) := [(23120, 20521273435, 20521273440), (23902, 0, 0), (23990, 0, 0),
  (23692, 0, 0), (22640, 0, 0), (22326, 0, 0), (21834, 0, 0), (21576, 0, 0), (21894, 0, 0), (22044,
  0, 0), (21586, 0, 0), (22080, 0, 0), (22116, 0, 0), (22598, 0, 0), (22570, 0, 0), (22814, 0, 0),
  (23470, 0, 0), (23766, 0, 0)]

theorem chunk2370 : resEqT (outerT3 2 1 1 10 817078018 817055363992045564 817057809033083305
  20521245123 20521245159 gs2370)
    817486036 817462674326730332 817465119919216130 20521744363 20521744399 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
