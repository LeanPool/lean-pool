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

/-- Prime counts and logarithm checkpoints from `829959467` through `830386940`. -/
def gs2401 : List (ℕ × ℕ × ℕ) := [(28362, 20536921592, 20536921597), (28486, 0, 0), (28937, 0, 0),
  (28814, 0, 0), (29205, 0, 0), (28301, 0, 0), (28938, 0, 0), (28506, 0, 0), (28876, 0, 0), (28322,
  0, 0), (27952, 0, 0), (27891, 0, 0), (27541, 0, 0), (28836, 0, 0), (28506, 0, 0)]

theorem chunk2401 : resEqT (outerT3 2 1 1 10 829959467 829930211398373237 829932676806611697
  20536887408 20536887441 gs2401)
    830386940 830358348904187475 830360815028523254 20537402324 20537402359 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
