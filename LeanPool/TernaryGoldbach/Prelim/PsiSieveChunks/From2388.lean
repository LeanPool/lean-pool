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

/-- Prime counts and logarithm checkpoints from `824537998` through `824955674`. -/
def gs2388 : List (ℕ × ℕ × ℕ) := [(27620, 20530367280, 20530367285), (27688, 0, 0), (27570, 0, 0),
  (27774, 0, 0), (27738, 0, 0), (28872, 0, 0), (28963, 0, 0), (28621, 0, 0), (28025, 0, 0), (27512,
  0, 0), (27614, 0, 0), (27738, 0, 0), (27533, 0, 0), (27204, 0, 0), (27204, 0, 0)]

theorem chunk2388 : resEqT (outerT3 2 1 1 10 824537998 824510553292018140 824513009682824736
  20530333769 20530333805 gs2388)
    824955674 824925209212660712 824927666285902441 20530840197 20530840233 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
