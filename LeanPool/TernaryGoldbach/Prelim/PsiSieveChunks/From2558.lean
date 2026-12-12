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

/-- Prime counts and logarithm checkpoints from `894732943` through `895133576`. -/
def gs2558 : List (ℕ × ℕ × ℕ) := [(19850, 20612058027, 20612058032), (19706, 0, 0), (19644, 0, 0),
  (19623, 0, 0), (19726, 0, 0), (20077, 0, 0), (19603, 0, 0), (19933, 0, 0), (19685, 0, 0), (19603,
  0, 0), (19129, 0, 0), (19314, 0, 0), (19232, 0, 0), (19211, 0, 0), (18676, 0, 0), (18799, 0, 0),
  (18366, 0, 0), (18140, 0, 0), (17892, 0, 0), (16944, 0, 0), (17480, 0, 0)]

theorem chunk2558 : resEqT (outerT3 2 1 1 10 894732943 894692969301486979 894695527533361561
  20612035825 20612035863 gs2558)
    895133576 895091424680609286 895093983325721955 20612483495 20612483529 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
