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

/-- Prime counts and logarithm checkpoints from `213774448` through `214149199`. -/
def gs888 : List (ℕ × ℕ × ℕ) := [(9514, 19180476537, 19180476542), (9323, 0, 0), (9092, 0, 0),
  (9034, 0, 0), (9054, 0, 0), (9304, 0, 0), (8612, 0, 0), (8977, 0, 0), (9169, 0, 0), (9323, 0, 0),
  (9476, 0, 0), (9438, 0, 0), (9687, 0, 0), (9265, 0, 0), (9169, 0, 0), (9322, 0, 0), (9400, 0, 0),
  (9265, 0, 0), (9572, 0, 0), (9495, 0, 0), (9687, 0, 0), (9246, 0, 0), (9112, 0, 0), (9553, 0, 0),
  (9687, 0, 0), (9688, 0, 0), (9706, 0, 0), (9304, 0, 0), (9342, 0, 0), (9246, 0, 0), (9304, 0, 0),
  (9170, 0, 0), (8920, 0, 0), (9016, 0, 0), (9610, 0, 0), (9707, 0, 0), (9937, 0, 0), (9515, 0, 0),
  (9515, 0, 0), (9995, 0, 0)]

theorem chunk888 : resEqT (outerT3 2 1 1 10 213774448 213754720766117613 213756012301100222
  19180431966 19180432105 gs888)
    214149199 214129599840889543 214130892233305812 19182183460 19182183581 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
