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

/-- Prime counts and logarithm checkpoints from `745118418` through `745520032`. -/
def gs2194 : List (ℕ × ℕ × ℕ) := [(26600, 20429089410, 20429089415), (26661, 0, 0), (25639, 0, 0),
  (24475, 0, 0), (24312, 0, 0), (24679, 0, 0), (24639, 0, 0), (24618, 0, 0), (24557, 0, 0), (23903,
  0, 0), (24353, 0, 0), (24516, 0, 0), (24966, 0, 0), (25987, 0, 0), (25456, 0, 0), (26253, 0, 0)]

theorem chunk2194 : resEqT (outerT3 2 1 1 10 745118418 745090424774623443 745092778886030688
  20429053696 20429053734 gs2194)
    745520032 745490655336350648 745493010108417835 20429592544 20429592581 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
