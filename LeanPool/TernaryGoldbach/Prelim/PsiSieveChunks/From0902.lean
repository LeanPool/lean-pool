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

/-- Prime counts and logarithm checkpoints from `219341045` through `219737888`. -/
def gs902 : List (ℕ × ℕ × ℕ) := [(10794, 19206187567, 19206187572), (10488, 0, 0), (10813, 0, 0),
  (10564, 0, 0), (10238, 0, 0), (10123, 0, 0), (9834, 0, 0), (9757, 0, 0), (9393, 0, 0), (9911, 0,
  0), (9758, 0, 0), (9469, 0, 0), (9566, 0, 0), (9373, 0, 0), (9816, 0, 0), (10334, 0, 0), (9911, 0,
  0), (9873, 0, 0), (9969, 0, 0), (9527, 0, 0), (9950, 0, 0), (9931, 0, 0), (9815, 0, 0), (10162, 0,
  0), (10027, 0, 0), (9777, 0, 0), (9662, 0, 0), (9873, 0, 0), (9431, 0, 0), (9720, 0, 0), (9585, 0,
  0), (9624, 0, 0), (9585, 0, 0), (9873, 0, 0), (10047, 0, 0), (9873, 0, 0), (9797, 0, 0), (10296,
  0, 0), (10104, 0, 0), (10200, 0, 0)]

theorem chunk902 : resEqT (outerT3 2 1 1 10 219341045 219322219402305157 219323525819486241
  19206138298 19206138423 gs902)
    219737888 219718229780492086 219719537131414724 19207945917 19207946040 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
