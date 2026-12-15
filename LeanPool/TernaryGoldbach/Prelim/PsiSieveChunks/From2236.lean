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

/-- Prime counts and logarithm checkpoints from `762268324` through `762682329`. -/
def gs2236 : List (ℕ × ℕ × ℕ) := [(19061, 20451834186, 20451834191), (18858, 0, 0), (19102, 0, 0),
  (19369, 0, 0), (19512, 0, 0), (19675, 0, 0), (19880, 0, 0), (19901, 0, 0), (20330, 0, 0), (19737,
  0, 0), (20330, 0, 0), (20166, 0, 0), (20289, 0, 0), (20208, 0, 0), (20228, 0, 0), (19716, 0, 0),
  (20105, 0, 0), (19308, 0, 0), (19308, 0, 0), (19246, 0, 0), (19676, 0, 0)]

theorem chunk2236 : resEqT (outerT3 2 1 1 10 762268324 762232167476150620 762234542186752922
  20451809162 20451809201 gs2236)
    762682329 762646955854754473 762649331090311211 20452352141 20452352175 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
