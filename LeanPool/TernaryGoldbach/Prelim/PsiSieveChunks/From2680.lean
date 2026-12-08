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

/-- Prime counts and logarithm checkpoints from `944903416` through `945321333`. -/
def gs2680 : List (ℕ × ℕ × ℕ) := [(20233, 20666614685, 20666614690), (20399, 0, 0), (19923, 0, 0),
  (20110, 0, 0), (19572, 0, 0), (19282, 0, 0), (19262, 0, 0), (19366, 0, 0), (19861, 0, 0), (20130,
  0, 0), (19861, 0, 0), (19304, 0, 0), (19903, 0, 0), (19841, 0, 0), (20564, 0, 0), (20357, 0, 0),
  (20172, 0, 0), (20192, 0, 0), (19924, 0, 0), (19944, 0, 0), (19717, 0, 0)]

theorem chunk2680 : resEqT (outerT3 2 1 1 10 944903416 944862171429708574 944864787774316977
  20666593256 20666593295 gs2680)
    945321333 945279744205028047 945282360975543480 20667035447 20667035479 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
