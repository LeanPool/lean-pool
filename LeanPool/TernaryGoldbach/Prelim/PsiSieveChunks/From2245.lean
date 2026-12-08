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

/-- Prime counts and logarithm checkpoints from `765949577` through `766341156`. -/
def gs2245 : List (ℕ × ℕ × ℕ) := [(9963, 20456639904, 20456639909), (9553, 0, 0), (9493, 0, 0),
  (9635, 0, 0), (9635, 0, 0), (9800, 0, 0), (10085, 0, 0), (9820, 0, 0), (9206, 0, 0), (9492, 0, 0),
  (9676, 0, 0), (9799, 0, 0), (9677, 0, 0), (9267, 0, 0), (9676, 0, 0), (9656, 0, 0), (9431, 0, 0),
  (9718, 0, 0), (9410, 0, 0), (9861, 0, 0), (9451, 0, 0), (9533, 0, 0), (9534, 0, 0), (9778, 0, 0),
  (9984, 0, 0), (9819, 0, 0), (9350, 0, 0), (9635, 0, 0), (9636, 0, 0), (9697, 0, 0), (9758, 0, 0),
  (10392, 0, 0), (10598, 0, 0), (10576, 0, 0), (10556, 0, 0), (10168, 0, 0), (10106, 0, 0), (10045,
  0, 0), (10147, 0, 0), (9963, 0, 0)]

theorem chunk2245 : resEqT (outerT3 2 1 1 10 765949577 765904188701325259 765906567120520760
  20456626873 20456626927 gs2245)
    766341156 766295835598620382 766298214263188458 20457137974 20457138027 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
