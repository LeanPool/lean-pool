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

/-- Prime counts and logarithm checkpoints from `521884033` through `522285959`. -/
def gs1650 : List (ℕ × ℕ × ℕ) := [(12205, 20072979346, 20072979351), (11603, 0, 0), (11924, 0, 0),
  (11743, 0, 0), (12085, 0, 0), (11944, 0, 0), (11502, 0, 0), (11763, 0, 0), (11924, 0, 0), (11944,
  0, 0), (11724, 0, 0), (11683, 0, 0), (10920, 0, 0), (10760, 0, 0), (10800, 0, 0), (10860, 0, 0),
  (10579, 0, 0), (11101, 0, 0), (10760, 0, 0), (10478, 0, 0), (11001, 0, 0), (10940, 0, 0), (11142,
  0, 0), (10800, 0, 0), (10739, 0, 0), (10740, 0, 0), (10359, 0, 0), (10238, 0, 0), (10458, 0, 0),
  (10158, 0, 0), (10077, 0, 0), (10058, 0, 0), (9756, 0, 0), (9937, 0, 0), (9154, 0, 0), (9254, 0,
  0), (8813, 0, 0)]

theorem chunk1650 : resEqT (outerT3 2 1 1 10 521884033 521850549258658914 521852538113637608
  20072955934 20072955992 gs1650)
    522285959 522249065073830909 522251054344916028 20073725783 20073725836 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
