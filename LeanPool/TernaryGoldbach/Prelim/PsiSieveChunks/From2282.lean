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

/-- Prime counts and logarithm checkpoints from `780810523` through `781213343`. -/
def gs2282 : List (ℕ × ℕ × ℕ) := [(14067, 20475861083, 20475861088), (14252, 0, 0), (14109, 0, 0),
  (13842, 0, 0), (13801, 0, 0), (13453, 0, 0), (13105, 0, 0), (13535, 0, 0), (13863, 0, 0), (13863,
  0, 0), (14231, 0, 0), (14682, 0, 0), (14477, 0, 0), (14149, 0, 0), (14211, 0, 0), (14109, 0, 0),
  (13494, 0, 0), (13249, 0, 0), (13842, 0, 0), (13453, 0, 0), (13208, 0, 0), (13781, 0, 0), (13883,
  0, 0), (13863, 0, 0), (13986, 0, 0), (14068, 0, 0), (14211, 0, 0), (14027, 0, 0), (14006, 0, 0)]

theorem chunk2282 : resEqT (outerT3 2 1 1 10 780810523 780768705008380977 780771096703503513
  20475843048 20475843092 gs2282)
    781213343 781171531172090324 781173923217732367 20476358814 20476358858 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
