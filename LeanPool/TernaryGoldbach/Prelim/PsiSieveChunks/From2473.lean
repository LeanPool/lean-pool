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

/-- Prime counts and logarithm checkpoints from `859770014` through `860196205`. -/
def gs2473 : List (ℕ × ℕ × ℕ) := [(28658, 20572208815, 20572208820), (29090, 0, 0), (28617, 0, 0),
  (27423, 0, 0), (28021, 0, 0), (28226, 0, 0), (28596, 0, 0), (28741, 0, 0), (27815, 0, 0), (28226,
  0, 0), (28659, 0, 0), (28226, 0, 0), (28535, 0, 0), (28597, 0, 0), (28761, 0, 0)]

theorem chunk2473 : resEqT (outerT3 2 1 1 10 859770014 859740028474262368 859742539154089553
  20572175470 20572175502 gs2473)
    860196205 860166124168104338 860168635532651383 20572671049 20572671082 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
