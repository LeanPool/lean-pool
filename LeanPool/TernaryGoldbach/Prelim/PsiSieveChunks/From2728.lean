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

/-- Prime counts and logarithm checkpoints from `964646946` through `965069790`. -/
def gs2728 : List (ℕ × ℕ × ℕ) := [(31156, 20687305028, 20687305033), (31197, 0, 0), (30867, 0, 0),
  (30659, 0, 0), (30660, 0, 0), (30267, 0, 0), (29873, 0, 0), (29605, 0, 0), (29750, 0, 0), (29811,
  0, 0), (29853, 0, 0), (29957, 0, 0), (29770, 0, 0), (29419, 0, 0)]

theorem chunk2728 : resEqT (outerT3 2 1 1 10 964646946 964615984869101980 964618624737170029
  20687272717 20687272746 gs2728)
    965069790 965036747447259862 965039387952587259 20687710963 20687710994 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
