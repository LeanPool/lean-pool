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

/-- Prime counts and logarithm checkpoints from `750439112` through `750848448`. -/
def gs2207 : List (ℕ × ℕ × ℕ) := [(18067, 20436193148, 20436193153), (17657, 0, 0), (17331, 0, 0),
  (17248, 0, 0), (17678, 0, 0), (18414, 0, 0), (18455, 0, 0), (18536, 0, 0), (18455, 0, 0), (17923,
  0, 0), (17494, 0, 0), (17127, 0, 0), (16227, 0, 0), (16615, 0, 0), (17127, 0, 0), (17596, 0, 0),
  (17658, 0, 0), (17944, 0, 0), (18434, 0, 0), (18169, 0, 0), (17597, 0, 0), (18679, 0, 0), (18905,
  0, 0)]

theorem chunk2207 : resEqT (outerT3 2 1 1 10 750439112 750402390809777478 750404752209724721
  20436169055 20436169096 gs2207)
    750848448 750811936874022145 750814298750045539 20436714369 20436714409 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
