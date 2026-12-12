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

/-- Prime counts and logarithm checkpoints from `732693445` through `733108997`. -/
def gs2164 : List (ℕ × ℕ × ℕ) := [(23107, 20412269487, 20412269492), (22658, 0, 0), (22414, 0, 0),
  (22699, 0, 0), (22781, 0, 0), (22985, 0, 0), (22965, 0, 0), (22557, 0, 0), (22352, 0, 0), (22720,
  0, 0), (23190, 0, 0), (23679, 0, 0), (23332, 0, 0), (23108, 0, 0), (23394, 0, 0), (23659, 0, 0),
  (23823, 0, 0), (24129, 0, 0)]

theorem chunk2164 : resEqT (outerT3 2 1 1 10 732693445 732662415875257128 732664750272009552
  20412237932 20412237973 gs2164)
    733108997 733078973892957083 733081308933249452 20412804930 20412804969 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
