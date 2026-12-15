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

/-- Prime counts and logarithm checkpoints from `221637564` through `221947309`. -/
def gs909 : List (ℕ × ℕ × ℕ) := [(8149, 19216590775, 19216590780), (7648, 0, 0), (7611, 0, 0),
  (7956, 0, 0), (7630, 0, 0), (7437, 0, 0), (7629, 0, 0), (7572, 0, 0), (7707, 0, 0), (7725, 0, 0),
  (7784, 0, 0), (8225, 0, 0), (8014, 0, 0), (8187, 0, 0), (7515, 0, 0), (7206, 0, 0), (7054, 0, 0),
  (7091, 0, 0), (7668, 0, 0), (7669, 0, 0), (7860, 0, 0), (7783, 0, 0), (7476, 0, 0), (7438, 0, 0),
  (7649, 0, 0), (7515, 0, 0), (7783, 0, 0), (8130, 0, 0), (7437, 0, 0), (7649, 0, 0), (7227, 0, 0),
  (7457, 0, 0), (7841, 0, 0), (8014, 0, 0), (7938, 0, 0), (7706, 0, 0), (7765, 0, 0), (8283, 0, 0),
  (8534, 0, 0), (8783, 0, 0)]

theorem chunk909 : resEqT (outerT3 2 1 1 10 221637564 221615938268700175 221617249193484620
  19216553967 19216554058 gs909)
    221947309 221926085266717444 221927396756560872 19217950519 19217950609 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
