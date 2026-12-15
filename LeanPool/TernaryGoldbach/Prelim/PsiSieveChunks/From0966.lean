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

/-- Prime counts and logarithm checkpoints from `243827952` through `244239649`. -/
def gs966 : List (ℕ × ℕ × ℕ) := [(11897, 19312022209, 19312022214), (12187, 0, 0), (12225, 0, 0),
  (13481, 0, 0), (13384, 0, 0), (13326, 0, 0), (13385, 0, 0), (13442, 0, 0), (13558, 0, 0), (13500,
  0, 0), (13539, 0, 0), (13114, 0, 0), (12573, 0, 0), (12400, 0, 0), (11762, 0, 0), (11685, 0, 0),
  (11897, 0, 0), (11570, 0, 0), (11260, 0, 0), (11241, 0, 0), (11182, 0, 0), (10681, 0, 0), (11183,
  0, 0), (11029, 0, 0), (11569, 0, 0), (11473, 0, 0), (11067, 0, 0), (11685, 0, 0), (11377, 0, 0),
  (11202, 0, 0), (11357, 0, 0), (12052, 0, 0), (12207, 0, 0), (12207, 0, 0)]

theorem chunk966 : resEqT (outerT3 2 1 1 10 243827952 243808619883991349 243809988561426068
  19311973354 19311973479 gs966)
    244239649 244219924380208613 244221294120880864 19313660410 19313660529 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
