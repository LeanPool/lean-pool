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

/-- Prime counts and logarithm checkpoints from `973869725` through `974285520`. -/
def gs2750 : List (ℕ × ℕ × ℕ) := [(27797, 20696816640, 20696816645), (28355, 0, 0), (28439, 0, 0),
  (27548, 0, 0), (27838, 0, 0), (27507, 0, 0), (27673, 0, 0), (27528, 0, 0), (27818, 0, 0), (27941,
  0, 0), (27715, 0, 0), (27921, 0, 0), (27714, 0, 0), (26866, 0, 0), (27135, 0, 0)]

theorem chunk2750 : resEqT (outerT3 2 1 1 10 973869725 973835108628614709 973837761947643553
  20696788085 20696788115 gs2750)
    974285520 974250559253133284 974253213143761184 20697214946 20697214973 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
