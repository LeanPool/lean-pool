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

/-- Prime counts and logarithm checkpoints from `698434542` through `698853178`. -/
def gs2081 : List (ℕ × ℕ × ℕ) := [(25566, 20364388622, 20364388627), (25704, 0, 0), (25668, 0, 0),
  (25698, 0, 0), (26164, 0, 0), (25134, 0, 0), (24762, 0, 0), (25242, 0, 0), (24182, 0, 0), (23574,
  0, 0), (24186, 0, 0), (23664, 0, 0), (23656, 0, 0), (23240, 0, 0), (23460, 0, 0), (24318, 0, 0),
  (24418, 0, 0)]

theorem chunk2081 : resEqT (outerT3 2 1 1 10 698434542 698409261213044265 698411538999164136
  20364352000 20364352038 gs2081)
    698853178 698829118862375974 698831397376527744 20364951213 20364951254 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
