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

/-- Prime counts and logarithm checkpoints from `766341156` through `766665417`. -/
def gs2246 : List (ℕ × ℕ × ℕ) := [(10045, 20457151107, 20457151112), (9533, 0, 0), (9493, 0, 0),
  (9063, 0, 0), (9328, 0, 0), (8981, 0, 0), (8797, 0, 0), (9002, 0, 0), (8654, 0, 0), (8612, 0, 0),
  (8449, 0, 0), (7693, 0, 0), (7078, 0, 0), (7549, 0, 0), (7283, 0, 0), (7652, 0, 0), (7958, 0, 0),
  (7794, 0, 0), (7877, 0, 0), (7651, 0, 0), (7713, 0, 0), (8203, 0, 0), (8224, 0, 0), (7877, 0, 0),
  (8306, 0, 0), (8367, 0, 0), (8224, 0, 0), (7386, 0, 0), (7385, 0, 0), (7161, 0, 0), (7405, 0, 0),
  (7325, 0, 0), (7283, 0, 0), (7180, 0, 0), (7447, 0, 0), (7815, 0, 0), (7856, 0, 0), (8143, 0, 0),
  (8285, 0, 0), (8184, 0, 0)]

theorem chunk2246 : resEqT (outerT3 2 1 1 10 766341156 766295835598620382 766298214263188458
  20457137974 20457138027 gs2246)
    766665417 766618345651253234 766620724484060943 20457561018 20457561065 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
