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

/-- Prime counts and logarithm checkpoints from `211751743` through `212157485`. -/
def gs883 : List (ℕ × ℕ × ℕ) := [(13383, 19170988320, 19170988325), (13382, 0, 0), (13670, 0, 0),
  (13344, 0, 0), (12826, 0, 0), (12366, 0, 0), (12060, 0, 0), (12750, 0, 0), (12999, 0, 0), (12788,
  0, 0), (12309, 0, 0), (12385, 0, 0), (12290, 0, 0), (12098, 0, 0), (12003, 0, 0), (11465, 0, 0),
  (11312, 0, 0), (11888, 0, 0), (11830, 0, 0), (12386, 0, 0), (12213, 0, 0), (12022, 0, 0), (12213,
  0, 0), (12291, 0, 0), (12597, 0, 0), (12424, 0, 0), (12386, 0, 0), (12137, 0, 0), (11965, 0, 0),
  (11543, 0, 0), (11676, 0, 0), (11160, 0, 0), (11581, 0, 0)]

theorem chunk883 : resEqT (outerT3 2 1 1 10 211751743 211736022628010924 211737308377232786
  19170925051 19170925199 gs883)
    212157485 212139705181910920 212140992156636482 19172839340 19172839484 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
