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

/-- Prime counts and logarithm checkpoints from `209313148` through `209721730`. -/
def gs877 : List (ℕ × ℕ × ℕ) := [(10174, 19159390607, 19159390612), (10807, 0, 0), (11036, 0, 0),
  (11650, 0, 0), (11841, 0, 0), (11114, 0, 0), (11017, 0, 0), (10807, 0, 0), (10520, 0, 0), (10653,
  0, 0), (10903, 0, 0), (11267, 0, 0), (10979, 0, 0), (11516, 0, 0), (11746, 0, 0), (11631, 0, 0),
  (11918, 0, 0), (11459, 0, 0), (11439, 0, 0), (11229, 0, 0), (11363, 0, 0), (11305, 0, 0), (11382,
  0, 0), (11229, 0, 0), (11344, 0, 0), (11919, 0, 0), (12225, 0, 0), (12398, 0, 0), (12455, 0, 0),
  (12532, 0, 0), (12705, 0, 0), (12915, 0, 0), (13663, 0, 0), (13624, 0, 0), (13817, 0, 0)]

theorem chunk877 : resEqT (outerT3 2 1 1 10 209313148 209294387410395369 209295665641070536
  19159341936 19159342071 gs877)
    209721730 209707004282154206 209708283720993795 19161292039 19161292186 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
