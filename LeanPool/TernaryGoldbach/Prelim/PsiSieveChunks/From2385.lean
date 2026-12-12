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

/-- Prime counts and logarithm checkpoints from `823300630` through `823721782`. -/
def gs2385 : List (ℕ × ℕ × ℕ) := [(28178, 20528866200, 20528866205), (27352, 0, 0), (26772, 0, 0),
  (27104, 0, 0), (26452, 0, 0), (26420, 0, 0), (26248, 0, 0), (26660, 0, 0), (26772, 0, 0), (26554,
  0, 0), (25578, 0, 0), (25418, 0, 0), (25240, 0, 0), (25164, 0, 0), (25350, 0, 0), (25890, 0, 0)]

theorem chunk2385 : resEqT (outerT3 2 1 1 10 823300630 823273092690629155 823275547151255725
  20528831959 20528831995 gs2385)
    823721782 823696299491121595 823698754611689411 20529343371 20529343405 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
