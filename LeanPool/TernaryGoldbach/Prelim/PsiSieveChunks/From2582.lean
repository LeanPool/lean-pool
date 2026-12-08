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

/-- Prime counts and logarithm checkpoints from `904485441` through `904892183`. -/
def gs2582 : List (ℕ × ℕ × ℕ) := [(13756, 20622891973, 20622891978), (13529, 0, 0), (13612, 0, 0),
  (12931, 0, 0), (12580, 0, 0), (12106, 0, 0), (11446, 0, 0), (11529, 0, 0), (10786, 0, 0), (10168,
  0, 0), (9899, 0, 0), (9879, 0, 0), (9611, 0, 0), (9796, 0, 0), (9487, 0, 0), (9652, 0, 0), (10291,
  0, 0), (10972, 0, 0), (10910, 0, 0), (10807, 0, 0), (10456, 0, 0), (10683, 0, 0), (9755, 0, 0),
  (9982, 0, 0), (9549, 0, 0), (9404, 0, 0), (9941, 0, 0), (9673, 0, 0), (9590, 0, 0), (9899, 0, 0),
  (9714, 0, 0), (9714, 0, 0), (9322, 0, 0), (9528, 0, 0), (9013, 0, 0), (9301, 0, 0), (9240, 0, 0),
  (9033, 0, 0), (9198, 0, 0)]

theorem chunk2582 : resEqT (outerT3 2 1 1 10 904485441 904439048383300273 904441614573698769
  20622876745 20622876786 gs2582)
    904892183 904841652483404971 904844218902455984 20623326336 20623326384 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
