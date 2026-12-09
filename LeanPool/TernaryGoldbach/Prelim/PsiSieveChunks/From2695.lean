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

/-- Prime counts and logarithm checkpoints from `951015629` through `951429170`. -/
def gs2695 : List (ℕ × ℕ × ℕ) := [(21108, 20673063247, 20673063252), (21005, 0, 0), (21438, 0, 0),
  (21336, 0, 0), (21190, 0, 0), (21108, 0, 0), (20550, 0, 0), (19516, 0, 0), (19785, 0, 0), (19620,
  0, 0), (20612, 0, 0), (19929, 0, 0), (19144, 0, 0), (19475, 0, 0), (19206, 0, 0), (18752, 0, 0),
  (17945, 0, 0), (17759, 0, 0), (18276, 0, 0), (18131, 0, 0), (17656, 0, 0)]

theorem chunk2695 : resEqT (outerT3 2 1 1 10 951015629 950975060725593970 950977683643829323
  20673041038 20673041069 gs2695)
    951429170 951385424695750840 951388048026861373 20673475783 20673475819 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
