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

/-- Prime counts and logarithm checkpoints from `911815222` through `912227178`. -/
def gs2600 : List (ℕ × ℕ × ℕ) := [(24243, 20630974505, 20630974510), (24531, 0, 0), (24592, 0, 0),
  (24593, 0, 0), (25357, 0, 0), (25067, 0, 0), (25522, 0, 0), (26017, 0, 0), (25542, 0, 0), (25975,
  0, 0), (26223, 0, 0), (26760, 0, 0), (27255, 0, 0), (26429, 0, 0), (26677, 0, 0), (27173, 0, 0)]

theorem chunk2600 : resEqT (outerT3 2 1 1 10 911815222 911779072493968237 911781645382722296
  20630947905 20630947937 gs2600)
    912227178 912193717534584144 912196290991728664 20631399600 20631399632 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
