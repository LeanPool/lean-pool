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

/-- Prime counts and logarithm checkpoints from `916809226` through `917227292`. -/
def gs2612 : List (ℕ × ℕ × ℕ) := [(31097, 20636443883, 20636443888), (29862, 0, 0), (29903, 0, 0),
  (29532, 0, 0), (29944, 0, 0), (30130, 0, 0), (29367, 0, 0), (30172, 0, 0), (30130, 0, 0), (30028,
  0, 0), (29119, 0, 0), (29161, 0, 0), (29697, 0, 0), (29924, 0, 0)]

theorem chunk2612 : resEqT (outerT3 2 1 1 10 916809226 916779765435029400 916782345549440165
  20636409950 20636409982 gs2612)
    917227292 917196831575463307 917199412348381535 20636865849 20636865881 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
