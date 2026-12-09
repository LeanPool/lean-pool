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

/-- Prime counts and logarithm checkpoints from `825377540` through `825803808`. -/
def gs2390 : List (ℕ × ℕ × ℕ) := [(28132, 20531385545, 20531385550), (27970, 0, 0), (28196, 0, 0),
  (28650, 0, 0), (28318, 0, 0), (28374, 0, 0), (28326, 0, 0), (28562, 0, 0), (29160, 0, 0), (28704,
  0, 0), (28776, 0, 0), (28324, 0, 0), (28374, 0, 0), (28590, 0, 0), (27812, 0, 0)]

theorem chunk2390 : resEqT (outerT3 2 1 1 10 825377540 825348929608297121 825351387385529686
  20531351447 20531351481 gs2390)
    825803808 825776397363810227 825778855858152861 20531867764 20531867802 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
