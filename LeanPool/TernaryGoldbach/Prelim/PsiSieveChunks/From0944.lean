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

/-- Prime counts and logarithm checkpoints from `234951908` through `235322968`. -/
def gs944 : List (ℕ × ℕ × ℕ) := [(8558, 19274927826, 19274927831), (9021, 0, 0), (8867, 0, 0),
  (9060, 0, 0), (9214, 0, 0), (9137, 0, 0), (8848, 0, 0), (9002, 0, 0), (8713, 0, 0), (8713, 0, 0),
  (9234, 0, 0), (9137, 0, 0), (9233, 0, 0), (9214, 0, 0), (9716, 0, 0), (9291, 0, 0), (9735, 0, 0),
  (9947, 0, 0), (9869, 0, 0), (9716, 0, 0), (9677, 0, 0), (9253, 0, 0), (9523, 0, 0), (8829, 0, 0),
  (8655, 0, 0), (8405, 0, 0), (8482, 0, 0), (8482, 0, 0), (9041, 0, 0), (8674, 0, 0), (9061, 0, 0),
  (9214, 0, 0), (9485, 0, 0), (9099, 0, 0), (9349, 0, 0), (9543, 0, 0), (10139, 0, 0), (10102, 0,
  0), (10776, 0, 0), (11046, 0, 0)]

theorem chunk944 : resEqT (outerT3 2 1 1 10 234951908 234929810427931952 234931154024319128
  19274891360 19274891449 gs944)
    235322968 235303122179989978 235304466544147336 19276469411 19276469512 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
