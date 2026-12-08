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

/-- Prime counts and logarithm checkpoints from `512084882` through `512491282`. -/
def gs1624 : List (ℕ × ℕ × ℕ) := [(12996, 20054026330, 20054026335), (12835, 0, 0), (13076, 0, 0),
  (12975, 0, 0), (13898, 0, 0), (13577, 0, 0), (13477, 0, 0), (13858, 0, 0), (13116, 0, 0), (12936,
  0, 0), (12234, 0, 0), (11491, 0, 0), (11151, 0, 0), (11752, 0, 0), (11632, 0, 0), (11271, 0, 0),
  (11993, 0, 0), (11452, 0, 0), (11071, 0, 0), (11210, 0, 0), (11713, 0, 0), (11913, 0, 0), (12053,
  0, 0), (12474, 0, 0), (12334, 0, 0), (12355, 0, 0), (12053, 0, 0), (12093, 0, 0), (12435, 0, 0),
  (11953, 0, 0), (12033, 0, 0), (12395, 0, 0), (12595, 0, 0)]

theorem chunk1624 : resEqT (outerT3 2 1 1 10 512084882 512052619545613965 512054598035061282
  20054000925 20054000982 gs1624)
    512491282 512458139285131849 512460118262852894 20054794232 20054794284 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
