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

/-- Prime counts and logarithm checkpoints from `990403325` through `990819872`. -/
def gs2790 : List (ℕ × ℕ × ℕ) := [(27177, 20713650255, 20713650260), (27633, 0, 0), (27695, 0, 0),
  (27633, 0, 0), (27488, 0, 0), (27737, 0, 0), (27488, 0, 0), (27571, 0, 0), (27405, 0, 0), (27675,
  0, 0), (27384, 0, 0), (27696, 0, 0), (29000, 0, 0), (28648, 0, 0), (28317, 0, 0)]

theorem chunk2790 : resEqT (outerT3 2 1 1 10 990403325 990367561574237264 990370235796376992
  20713622802 20713622832 gs2790)
    990819872 990785235020222471 990787909808054851 20714043298 20714043327 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
