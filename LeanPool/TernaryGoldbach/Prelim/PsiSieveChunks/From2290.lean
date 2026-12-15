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

/-- Prime counts and logarithm checkpoints from `784089501` through `784499347`. -/
def gs2290 : List (ℕ × ℕ × ℕ) := [(18679, 20480057551, 20480057556), (19375, 0, 0), (20173, 0, 0),
  (19396, 0, 0), (19579, 0, 0), (19191, 0, 0), (19661, 0, 0), (19048, 0, 0), (18986, 0, 0), (19067,
  0, 0), (18720, 0, 0), (18085, 0, 0), (18207, 0, 0), (17819, 0, 0), (17573, 0, 0), (18064, 0, 0),
  (17982, 0, 0), (18495, 0, 0), (18208, 0, 0), (17941, 0, 0), (18003, 0, 0), (17594, 0, 0)]

theorem chunk2290 : resEqT (outerT3 2 1 1 10 784089501 784052177167165686 784054572208469560
  20480033712 20480033751 gs2290)
    784499347 784460779281584415 784463174797811642 20480556280 20480556314 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
