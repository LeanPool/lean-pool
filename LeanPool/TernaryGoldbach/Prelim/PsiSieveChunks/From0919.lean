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

/-- Prime counts and logarithm checkpoints from `225498153` through `225897490`. -/
def gs919 : List (ℕ × ℕ × ℕ) := [(10175, 19233867645, 19233867650), (10099, 0, 0), (9925, 0, 0),
  (10098, 0, 0), (10157, 0, 0), (9887, 0, 0), (10290, 0, 0), (10849, 0, 0), (10387, 0, 0), (10464,
  0, 0), (10445, 0, 0), (10272, 0, 0), (10464, 0, 0), (9887, 0, 0), (9695, 0, 0), (9676, 0, 0),
  (9637, 0, 0), (9175, 0, 0), (9541, 0, 0), (9291, 0, 0), (9253, 0, 0), (9406, 0, 0), (9734, 0, 0),
  (9560, 0, 0), (9887, 0, 0), (9888, 0, 0), (10137, 0, 0), (9830, 0, 0), (9676, 0, 0), (9426, 0, 0),
  (9599, 0, 0), (9849, 0, 0), (10022, 0, 0), (9849, 0, 0), (10638, 0, 0), (10310, 0, 0), (10407, 0,
  0), (10542, 0, 0), (10234, 0, 0), (10676, 0, 0)]

theorem chunk919 : resEqT (outerT3 2 1 1 10 225498153 225478295443866937 225479616599265897
  19233822460 19233822592 gs919)
    225897490 225878627010227935 225879949088933512 19235591807 19235591931 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
