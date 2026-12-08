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

/-- Prime counts and logarithm checkpoints from `679933803` through `680351678`. -/
def gs2036 : List (ℕ × ℕ × ℕ) := [(25524, 20337543539, 20337543544), (25423, 0, 0), (25728, 0, 0),
  (26338, 0, 0), (25505, 0, 0), (24650, 0, 0), (24487, 0, 0), (24569, 0, 0), (24264, 0, 0), (23837,
  0, 0), (23796, 0, 0), (23512, 0, 0), (23450, 0, 0), (23837, 0, 0), (23878, 0, 0), (24244, 0, 0),
  (24833, 0, 0)]

theorem chunk2036 : resEqT (outerT3 2 1 1 10 679933803 679907176759445268 679909424642754123
  20337505984 20337506022 gs2036)
    680351678 680324325292956326 680326573918767438 20338120375 20338120418 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
