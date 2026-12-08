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

/-- Prime counts and logarithm checkpoints from `995367532` through `995772556`. -/
def gs2802 : List (ℕ × ℕ × ℕ) := [(29712, 20718652453, 20718652458), (29815, 0, 0), (29090, 0, 0),
  (29255, 0, 0), (29339, 0, 0), (28841, 0, 0), (29194, 0, 0), (29546, 0, 0), (28738, 0, 0), (28282,
  0, 0), (28448, 0, 0), (28282, 0, 0), (28200, 0, 0), (28282, 0, 0)]

theorem chunk2802 : resEqT (outerT3 2 1 1 10 995367532 995334145277686445 995336826481248278
  20718622592 20718622621 gs2802)
    995772556 995738265702855549 995740947473675800 20719029418 20719029446 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
