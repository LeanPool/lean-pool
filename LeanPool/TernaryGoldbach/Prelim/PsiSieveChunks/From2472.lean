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

/-- Prime counts and logarithm checkpoints from `859367346` through `859770014`. -/
def gs2472 : List (ℕ × ℕ × ℕ) := [(28032, 20571739649, 20571739654), (28590, 0, 0), (29020, 0, 0),
  (28670, 0, 0), (28890, 0, 0), (28738, 0, 0), (29366, 0, 0), (29566, 0, 0), (29473, 0, 0), (28144,
  0, 0), (28164, 0, 0), (28925, 0, 0), (28720, 0, 0), (28370, 0, 0)]

theorem chunk2472 : resEqT (outerT3 2 1 1 10 859367346 859339698816567408 859342208844837179
  20571707015 20571707049 gs2472)
    859770014 859740028474262368 859742539154089553 20572175470 20572175502 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
