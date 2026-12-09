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

/-- Prime counts and logarithm checkpoints from `514482679` through `514799765`. -/
def gs1630 : List (ℕ × ℕ × ℕ) := [(8846, 20058689638, 20058689643), (8586, 0, 0), (8265, 0, 0),
  (8264, 0, 0), (7703, 0, 0), (7924, 0, 0), (8304, 0, 0), (8124, 0, 0), (8225, 0, 0), (8044, 0, 0),
  (8505, 0, 0), (8505, 0, 0), (8285, 0, 0), (8164, 0, 0), (8044, 0, 0), (7844, 0, 0), (7703, 0, 0),
  (7502, 0, 0), (7282, 0, 0), (7643, 0, 0), (7703, 0, 0), (7241, 0, 0), (7623, 0, 0), (7944, 0, 0),
  (7823, 0, 0), (8144, 0, 0), (8105, 0, 0), (8284, 0, 0), (8085, 0, 0), (7843, 0, 0), (7182, 0, 0),
  (7582, 0, 0), (7723, 0, 0), (7402, 0, 0), (7383, 0, 0), (7602, 0, 0), (8085, 0, 0), (7903, 0, 0),
  (7924, 0, 0), (7743, 0, 0)]

theorem chunk1630 : resEqT (outerT3 2 1 1 10 514482679 514446161575949413 514448142731315906
  20058672419 20058672476 gs1630)
    514799765 514762090408425512 514764071807199856 20059288549 20059288602 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
