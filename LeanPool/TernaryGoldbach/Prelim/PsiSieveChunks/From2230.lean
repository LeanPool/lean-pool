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

/-- Prime counts and logarithm checkpoints from `759837895` through `760239566`. -/
def gs2230 : List (ℕ × ℕ × ℕ) := [(16176, 20448636958, 20448636963), (16584, 0, 0), (16482, 0, 0),
  (16912, 0, 0), (16932, 0, 0), (16912, 0, 0), (16605, 0, 0), (16543, 0, 0), (16728, 0, 0), (16830,
  0, 0), (16626, 0, 0), (16359, 0, 0), (16483, 0, 0), (16196, 0, 0), (16912, 0, 0), (17075, 0, 0),
  (17300, 0, 0), (17546, 0, 0), (16974, 0, 0), (16768, 0, 0), (16278, 0, 0), (16912, 0, 0), (17240,
  0, 0), (16298, 0, 0)]

theorem chunk2230 : resEqT (outerT3 2 1 1 10 759837895 759798940920919733 759801313017305047
  20448615650 20448615696 gs2230)
    760239566 760200352200035982 760202724729227760 20449144139 20449144182 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
