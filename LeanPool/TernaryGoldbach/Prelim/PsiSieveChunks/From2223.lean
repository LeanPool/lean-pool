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

/-- Prime counts and logarithm checkpoints from `756965767` through `757379100`. -/
def gs2223 : List (ℕ × ℕ × ℕ) := [(20241, 20444855325, 20444855330), (20446, 0, 0), (20814, 0, 0),
  (20690, 0, 0), (21612, 0, 0), (21365, 0, 0), (20957, 0, 0), (20834, 0, 0), (21427, 0, 0), (21060,
  0, 0), (20609, 0, 0), (20098, 0, 0), (20344, 0, 0), (20446, 0, 0), (20609, 0, 0), (20385, 0, 0),
  (20569, 0, 0), (20589, 0, 0), (19751, 0, 0), (20487, 0, 0)]

theorem chunk2223 : resEqT (outerT3 2 1 1 10 756965767 756930982823611144 756933351643463609
  20444828572 20444828607 gs2223)
    757379100 757344198482212126 757346567854274230 20445374458 20445374496 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
