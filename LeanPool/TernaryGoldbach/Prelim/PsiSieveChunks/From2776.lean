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

/-- Prime counts and logarithm checkpoints from `984591735` through `985007190`. -/
def gs2776 : List (ℕ × ℕ × ℕ) := [(27687, 20707765748, 20707765753), (27666, 0, 0), (27398, 0, 0),
  (27790, 0, 0), (27936, 0, 0), (27874, 0, 0), (26734, 0, 0), (26652, 0, 0), (27708, 0, 0), (27501,
  0, 0), (28330, 0, 0), (28391, 0, 0), (27874, 0, 0), (28102, 0, 0), (27812, 0, 0)]

theorem chunk2776 : resEqT (outerT3 2 1 1 10 984591735 984556665940227455 984559332136067720
  20707737616 20707737646 gs2776)
    985007190 984972957555356867 984975624317004290 20708159484 20708159514 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
