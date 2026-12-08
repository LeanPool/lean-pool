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

/-- Prime counts and logarithm checkpoints from `201219815` through `201622739`. -/
def gs857 : List (ℕ × ℕ × ℕ) := [(11722, 19119966726, 19119966731), (10822, 0, 0), (10708, 0, 0),
  (10766, 0, 0), (10803, 0, 0), (11052, 0, 0), (11358, 0, 0), (11359, 0, 0), (11243, 0, 0), (10823,
  0, 0), (10995, 0, 0), (10651, 0, 0), (10976, 0, 0), (10957, 0, 0), (11148, 0, 0), (11148, 0, 0),
  (11645, 0, 0), (11282, 0, 0), (11569, 0, 0), (11646, 0, 0), (11492, 0, 0), (11455, 0, 0), (11569,
  0, 0), (12028, 0, 0), (11473, 0, 0), (11149, 0, 0), (10708, 0, 0), (10193, 0, 0), (10689, 0, 0),
  (10346, 0, 0), (10384, 0, 0), (10116, 0, 0), (9580, 0, 0), (9447, 0, 0), (9447, 0, 0), (9848, 0,
  0), (10327, 0, 0)]

theorem chunk857 : resEqT (outerT3 2 1 1 10 201219815 201203166645615263 201204421797292795
  19119908401 19119908551 gs857)
    201622739 201605144981346993 201606401274545727 19121908807 19121908953 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
