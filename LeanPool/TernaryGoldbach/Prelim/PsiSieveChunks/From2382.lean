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

/-- Prime counts and logarithm checkpoints from `822063798` through `822482622`. -/
def gs2382 : List (ℕ × ℕ × ℕ) := [(28392, 20527363098, 20527363103), (28008, 0, 0), (28602, 0, 0),
  (28108, 0, 0), (28814, 0, 0), (28878, 0, 0), (28870, 0, 0), (28595, 0, 0), (28719, 0, 0), (28174,
  0, 0), (27308, 0, 0), (27292, 0, 0), (27684, 0, 0), (26124, 0, 0), (25256, 0, 0)]

theorem chunk2382 : resEqT (outerT3 2 1 1 10 822063798 822037180104278365 822039632592151644
  20527328546 20527328581 gs2382)
    822482622 822457769457146050 822460222641657076 20527837897 20527837929 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
