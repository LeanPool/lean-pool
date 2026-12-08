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

/-- Prime counts and logarithm checkpoints from `516999213` through `517400288`. -/
def gs1638 : List (ℕ × ℕ × ℕ) := [(10734, 20063572670, 20063572675), (11417, 0, 0), (11096, 0, 0),
  (11035, 0, 0), (10695, 0, 0), (10834, 0, 0), (10575, 0, 0), (10533, 0, 0), (10213, 0, 0), (10815,
  0, 0), (10534, 0, 0), (10333, 0, 0), (9812, 0, 0), (9912, 0, 0), (9852, 0, 0), (9952, 0, 0),
  (9290, 0, 0), (9370, 0, 0), (9069, 0, 0), (9471, 0, 0), (9791, 0, 0), (9933, 0, 0), (9671, 0, 0),
  (10373, 0, 0), (9973, 0, 0), (9711, 0, 0), (9872, 0, 0), (10935, 0, 0), (11156, 0, 0), (10795, 0,
  0), (10675, 0, 0), (11036, 0, 0), (10674, 0, 0), (10354, 0, 0), (10313, 0, 0), (10494, 0, 0),
  (10073, 0, 0), (9732, 0, 0), (9972, 0, 0)]

theorem chunk1638 : resEqT (outerT3 2 1 1 10 516999213 516964472760551937 516966455896633061
  20063551879 20063551941 gs1638)
    517400288 517364728095621542 517366711629966116 20064327353 20064327414 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
