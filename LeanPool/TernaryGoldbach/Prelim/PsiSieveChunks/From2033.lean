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

/-- Prime counts and logarithm checkpoints from `678686353` through `679104618`. -/
def gs2033 : List (ℕ × ℕ × ℕ) := [(23671, 20335704528, 20335704533), (23123, 0, 0), (22838, 0, 0),
  (22512, 0, 0), (23103, 0, 0), (22899, 0, 0), (22675, 0, 0), (22838, 0, 0), (23184, 0, 0), (23875,
  0, 0), (23204, 0, 0), (23266, 0, 0), (23326, 0, 0), (23326, 0, 0), (23327, 0, 0), (23814, 0, 0),
  (23672, 0, 0), (23612, 0, 0)]

theorem chunk2033 : resEqT (outerT3 2 1 1 10 678686353 678657921524787915 678660167235219338
  20335669633 20335669677 gs2033)
    679104618 679076191575783951 679078437990817731 20336285728 20336285772 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
