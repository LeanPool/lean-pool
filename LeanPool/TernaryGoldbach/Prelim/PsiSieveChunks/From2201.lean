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

/-- Prime counts and logarithm checkpoints from `747995629` through `748408536`. -/
def gs2201 : List (ℕ × ℕ × ℕ) := [(22272, 20432937465, 20432937470), (21681, 0, 0), (21087, 0, 0),
  (21169, 0, 0), (20843, 0, 0), (21231, 0, 0), (20495, 0, 0), (21067, 0, 0), (21312, 0, 0), (21395,
  0, 0), (22375, 0, 0), (22518, 0, 0), (22518, 0, 0), (22784, 0, 0), (22682, 0, 0), (22334, 0, 0),
  (22151, 0, 0), (21394, 0, 0), (21599, 0, 0)]

theorem chunk2201 : resEqT (outerT3 2 1 1 10 747995629 747963202911352290 747965561291556212
  20432907673 20432907711 gs2201)
    748408536 748375707738369613 748378066705826772 20433459537 20433459577 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
