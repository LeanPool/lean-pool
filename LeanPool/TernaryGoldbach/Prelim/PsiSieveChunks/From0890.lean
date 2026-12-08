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

/-- Prime counts and logarithm checkpoints from `214515772` through `214915206`. -/
def gs890 : List (ℕ × ℕ × ℕ) := [(8902, 19183935318, 19183935323), (8863, 0, 0), (8826, 0, 0),
  (8825, 0, 0), (8729, 0, 0), (8653, 0, 0), (8595, 0, 0), (8633, 0, 0), (8557, 0, 0), (8768, 0, 0),
  (9113, 0, 0), (8806, 0, 0), (9555, 0, 0), (9439, 0, 0), (9324, 0, 0), (9727, 0, 0), (9497, 0, 0),
  (9248, 0, 0), (9286, 0, 0), (9766, 0, 0), (10149, 0, 0), (10303, 0, 0), (10456, 0, 0), (10668, 0,
  0), (10725, 0, 0), (10648, 0, 0), (10706, 0, 0), (10380, 0, 0), (10879, 0, 0), (10610, 0, 0),
  (10667, 0, 0), (10495, 0, 0), (10745, 0, 0), (10706, 0, 0), (10898, 0, 0), (11416, 0, 0), (11493,
  0, 0), (11934, 0, 0), (12318, 0, 0), (12126, 0, 0)]

theorem chunk890 : resEqT (outerT3 2 1 1 10 214515772 214495381626859739 214496674837702833
  19183893764 19183893879 gs890)
    214915206 214897379947552163 214898674144837556 19185754055 19185754184 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
