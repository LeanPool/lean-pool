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

/-- Prime counts and logarithm checkpoints from `360906243` through `361308003`. -/
def gs1253 : List (ℕ × ℕ × ℕ) := [(10680, 19704158357, 19704158362), (10858, 0, 0), (10858, 0, 0),
  (10345, 0, 0), (9892, 0, 0), (9951, 0, 0), (10207, 0, 0), (10188, 0, 0), (10030, 0, 0), (10345, 0,
  0), (10779, 0, 0), (11035, 0, 0), (11055, 0, 0), (11134, 0, 0), (10936, 0, 0), (10996, 0, 0),
  (11291, 0, 0), (11489, 0, 0), (10739, 0, 0), (10760, 0, 0), (10877, 0, 0), (11075, 0, 0), (10720,
  0, 0), (10720, 0, 0), (10306, 0, 0), (10267, 0, 0), (10266, 0, 0), (10050, 0, 0), (10484, 0, 0),
  (10306, 0, 0), (10267, 0, 0), (10346, 0, 0), (10089, 0, 0), (10346, 0, 0), (10484, 0, 0), (10739,
  0, 0), (10327, 0, 0), (10523, 0, 0)]

theorem chunk1253 : resEqT (outerT3 2 1 1 10 360906243 360878928874357921 360880597010536468
  19704128730 19704128805 gs1253)
    361308003 361280628291039063 361282297025541923 19705241307 19705241384 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
