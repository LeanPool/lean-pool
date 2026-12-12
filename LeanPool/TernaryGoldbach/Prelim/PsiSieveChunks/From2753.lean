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

/-- Prime counts and logarithm checkpoints from `975101197` through `975503541`. -/
def gs2753 : List (ℕ × ℕ × ℕ) := [(27115, 20698079620, 20698079625), (28088, 0, 0), (28585, 0, 0),
  (28233, 0, 0), (27592, 0, 0), (27301, 0, 0), (26764, 0, 0), (25977, 0, 0), (26122, 0, 0), (25522,
  0, 0), (26350, 0, 0), (26287, 0, 0), (26702, 0, 0), (25667, 0, 0), (26039, 0, 0)]

theorem chunk2753 : resEqT (outerT3 2 1 1 10 975101197 975065859186100830 975068514176566469
  20698051799 20698051829 gs2753)
    975503541 975466866964502232 975469522488689011 20698464333 20698464364 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
