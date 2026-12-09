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

/-- Prime counts and logarithm checkpoints from `221947309` through `222313277`. -/
def gs910 : List (ℕ × ℕ × ℕ) := [(8572, 19217989183, 19217989188), (8014, 0, 0), (7765, 0, 0),
  (7591, 0, 0), (7553, 0, 0), (7669, 0, 0), (7938, 0, 0), (8053, 0, 0), (8110, 0, 0), (8168, 0, 0),
  (8246, 0, 0), (8206, 0, 0), (8592, 0, 0), (8629, 0, 0), (8784, 0, 0), (9091, 0, 0), (9187, 0, 0),
  (9129, 0, 0), (9149, 0, 0), (9014, 0, 0), (8745, 0, 0), (9149, 0, 0), (9033, 0, 0), (9303, 0, 0),
  (9494, 0, 0), (9476, 0, 0), (9533, 0, 0), (9898, 0, 0), (9687, 0, 0), (9995, 0, 0), (10283, 0, 0),
  (10629, 0, 0), (10513, 0, 0), (10629, 0, 0), (10533, 0, 0), (10149, 0, 0), (10609, 0, 0), (10553,
  0, 0), (10379, 0, 0), (9918, 0, 0)]

theorem chunk910 : resEqT (outerT3 2 1 1 10 221947309 221926085266717444 221927396756560872
  19217950519 19217950609 gs910)
    222313277 222293009695604929 222294321981165444 19219598047 19219598157 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
