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

/-- Prime counts and logarithm checkpoints from `218544015` through `218934003`. -/
def gs900 : List (ℕ × ℕ × ℕ) := [(9429, 19202541135, 19202541140), (9294, 0, 0), (9410, 0, 0),
  (9256, 0, 0), (9506, 0, 0), (9737, 0, 0), (9832, 0, 0), (9852, 0, 0), (9506, 0, 0), (9564, 0, 0),
  (9678, 0, 0), (10121, 0, 0), (10063, 0, 0), (9698, 0, 0), (9737, 0, 0), (9621, 0, 0), (9775, 0,
  0), (9219, 0, 0), (9410, 0, 0), (9698, 0, 0), (9238, 0, 0), (9391, 0, 0), (9276, 0, 0), (9218, 0,
  0), (9333, 0, 0), (9488, 0, 0), (9909, 0, 0), (10198, 0, 0), (10044, 0, 0), (10198, 0, 0), (10544,
  0, 0), (10332, 0, 0), (10160, 0, 0), (9909, 0, 0), (10237, 0, 0), (10044, 0, 0), (9968, 0, 0),
  (9967, 0, 0), (10045, 0, 0), (10083, 0, 0)]

theorem chunk900 : resEqT (outerT3 2 1 1 10 218544015 218523877610945061 218525182105721028
  19202497927 19202498061 gs900)
    218934003 218915069432014089 218916374837023380 19204280825 19204280948 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
