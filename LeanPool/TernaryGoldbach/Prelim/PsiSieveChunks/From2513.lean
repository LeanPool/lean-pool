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

/-- Prime counts and logarithm checkpoints from `876253141` through `876673590`. -/
def gs2513 : List (ℕ × ℕ × ℕ) := [(26502, 20591195823, 20591195828), (26501, 0, 0), (26276, 0, 0),
  (25801, 0, 0), (25329, 0, 0), (25616, 0, 0), (25699, 0, 0), (25554, 0, 0), (26173, 0, 0), (26296,
  0, 0), (27161, 0, 0), (27388, 0, 0), (26955, 0, 0), (26708, 0, 0), (25987, 0, 0), (26503, 0, 0)]

theorem chunk2513 : resEqT (outerT3 2 1 1 10 876253141 876220440082568365 876222976359166545
  20591165566 20591165598 gs2513)
    876673590 876641183971946325 876643720861775243 20591645275 20591645309 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
