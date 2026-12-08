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

/-- Prime counts and logarithm checkpoints from `234641824` through `234951908`. -/
def gs943 : List (ℕ × ℕ × ℕ) := [(6495, 19273598434, 19273598439), (6612, 0, 0), (6341, 0, 0),
  (6207, 0, 0), (6187, 0, 0), (5898, 0, 0), (6284, 0, 0), (6303, 0, 0), (6669, 0, 0), (6919, 0, 0),
  (6978, 0, 0), (7190, 0, 0), (6746, 0, 0), (7170, 0, 0), (7344, 0, 0), (7421, 0, 0), (7845, 0, 0),
  (7845, 0, 0), (7845, 0, 0), (7749, 0, 0), (7729, 0, 0), (8077, 0, 0), (7787, 0, 0), (7806, 0, 0),
  (8077, 0, 0), (7980, 0, 0), (8385, 0, 0), (8153, 0, 0), (8790, 0, 0), (9040, 0, 0), (9600, 0, 0),
  (9483, 0, 0), (9214, 0, 0), (9291, 0, 0), (9060, 0, 0), (9156, 0, 0), (8481, 0, 0), (8790, 0, 0),
  (8636, 0, 0), (8501, 0, 0)]

theorem chunk943 : resEqT (outerT3 2 1 1 10 234641824 234617683826237119 234619026878231877
  19273570719 19273570793 gs943)
    234951908 234929810427931952 234931154024319128 19274891360 19274891449 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
