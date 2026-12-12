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

/-- Prime counts and logarithm checkpoints from `994953690` through `995367532`. -/
def gs2801 : List (ℕ × ℕ × ℕ) := [(28862, 20718235757, 20718235762), (28385, 0, 0), (27908, 0, 0),
  (28012, 0, 0), (28924, 0, 0), (29876, 0, 0), (30043, 0, 0), (30768, 0, 0), (31244, 0, 0), (30312,
  0, 0), (29794, 0, 0), (30126, 0, 0), (29732, 0, 0), (29856, 0, 0)]

theorem chunk2801 : resEqT (outerT3 2 1 1 10 994953690 994919466511970705 994922147120152810
  20718206737 20718206765 gs2801)
    995367532 995334145277686445 995336826481248278 20718622592 20718622621 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
