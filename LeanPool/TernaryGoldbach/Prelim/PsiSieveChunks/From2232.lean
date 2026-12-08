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

/-- Prime counts and logarithm checkpoints from `760641002` through `761041651`. -/
def gs2232 : List (ℕ × ℕ × ℕ) := [(16483, 20449693727, 20449693732), (16544, 0, 0), (17281, 0, 0),
  (17097, 0, 0), (16503, 0, 0), (16401, 0, 0), (16136, 0, 0), (15788, 0, 0), (15890, 0, 0), (15420,
  0, 0), (15583, 0, 0), (15645, 0, 0), (16012, 0, 0), (15298, 0, 0), (15788, 0, 0), (15706, 0, 0),
  (15869, 0, 0), (15932, 0, 0), (15481, 0, 0), (15481, 0, 0), (15788, 0, 0), (16197, 0, 0), (16177,
  0, 0), (16340, 0, 0), (15809, 0, 0)]

theorem chunk2232 : resEqT (outerT3 2 1 1 10 760641002 760602326011301810 760604698956124893
  20449672039 20449672081 gs2232)
    761041651 761002715097890494 761005088455811875 20450198630 20450198667 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
