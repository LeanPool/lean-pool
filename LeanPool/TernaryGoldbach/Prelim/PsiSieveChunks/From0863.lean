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

/-- Prime counts and logarithm checkpoints from `203646404` through `204047570`. -/
def gs863 : List (ℕ × ℕ × ℕ) := [(9165, 19131940735, 19131940740), (8839, 0, 0), (9261, 0, 0),
  (9184, 0, 0), (9720, 0, 0), (9949, 0, 0), (10007, 0, 0), (10179, 0, 0), (9318, 0, 0), (9127, 0,
  0), (9394, 0, 0), (9452, 0, 0), (9816, 0, 0), (9854, 0, 0), (10217, 0, 0), (9912, 0, 0), (9777, 0,
  0), (10332, 0, 0), (10218, 0, 0), (9911, 0, 0), (10180, 0, 0), (10160, 0, 0), (10333, 0, 0),
  (10102, 0, 0), (10008, 0, 0), (10581, 0, 0), (11002, 0, 0), (10850, 0, 0), (10772, 0, 0), (10964,
  0, 0), (11462, 0, 0), (11500, 0, 0), (11557, 0, 0), (11290, 0, 0), (11366, 0, 0), (11366, 0, 0),
  (11539, 0, 0), (11232, 0, 0), (11270, 0, 0)]

theorem chunk863 : resEqT (outerT3 2 1 1 10 203646404 203627028405506687 203628290260516842
  19131895663 19131895807 gs863)
    204047570 204030444638244703 204031707564409368 19133863640 19133863783 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
