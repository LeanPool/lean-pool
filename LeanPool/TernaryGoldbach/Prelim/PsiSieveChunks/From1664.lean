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

/-- Prime counts and logarithm checkpoints from `527493185` through `527894682`. -/
def gs1664 : List (ℕ × ℕ × ℕ) := [(13176, 20083671480, 20083671485), (12633, 0, 0), (12272, 0, 0),
  (11970, 0, 0), (11649, 0, 0), (11730, 0, 0), (10725, 0, 0), (11227, 0, 0), (11187, 0, 0), (11589,
  0, 0), (12191, 0, 0), (12674, 0, 0), (12312, 0, 0), (12493, 0, 0), (12091, 0, 0), (12031, 0, 0),
  (12412, 0, 0), (11930, 0, 0), (11409, 0, 0), (11589, 0, 0), (11689, 0, 0), (12011, 0, 0), (12513,
  0, 0), (12653, 0, 0), (13317, 0, 0), (13658, 0, 0), (13838, 0, 0), (14361, 0, 0), (14140, 0, 0),
  (14823, 0, 0), (14843, 0, 0), (14361, 0, 0)]

theorem chunk1664 : resEqT (outerT3 2 1 1 10 527493185 527460426806307392 527462421734170699
  20083646478 20083646532 gs1664)
    527894682 527863091264925859 527865086673477649 20084407331 20084407384 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
