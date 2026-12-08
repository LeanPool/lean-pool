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

/-- Prime counts and logarithm checkpoints from `219737888` through `220090948`. -/
def gs903 : List (ℕ × ℕ × ℕ) := [(9988, 19207991426, 19207991431), (10277, 0, 0), (10239, 0, 0),
  (9528, 0, 0), (9816, 0, 0), (9739, 0, 0), (9393, 0, 0), (8875, 0, 0), (8798, 0, 0), (9125, 0, 0),
  (8529, 0, 0), (8683, 0, 0), (8586, 0, 0), (8088, 0, 0), (8049, 0, 0), (8279, 0, 0), (8625, 0, 0),
  (8645, 0, 0), (8567, 0, 0), (8741, 0, 0), (8414, 0, 0), (8068, 0, 0), (8414, 0, 0), (8568, 0, 0),
  (8664, 0, 0), (8106, 0, 0), (8645, 0, 0), (8299, 0, 0), (8030, 0, 0), (8356, 0, 0), (8971, 0, 0),
  (9164, 0, 0), (9375, 0, 0), (8952, 0, 0), (8971, 0, 0), (8894, 0, 0), (9087, 0, 0), (8530, 0, 0),
  (8856, 0, 0), (8126, 0, 0)]

theorem chunk903 : resEqT (outerT3 2 1 1 10 219737888 219718229780492086 219719537131414724
  19207945917 19207946040 gs903)
    220090948 220069230891877135 220070538979882790 19209551363 19209551473 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
