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

/-- Prime counts and logarithm checkpoints from `903678150` through `904083699`. -/
def gs2580 : List (ℕ × ℕ × ℕ) := [(13364, 20621998612, 20621998617), (13652, 0, 0), (13570, 0, 0),
  (13734, 0, 0), (13343, 0, 0), (13281, 0, 0), (13859, 0, 0), (14230, 0, 0), (13817, 0, 0), (13508,
  0, 0), (13838, 0, 0), (13549, 0, 0), (13095, 0, 0), (13158, 0, 0), (13446, 0, 0), (13611, 0, 0),
  (13776, 0, 0), (14580, 0, 0), (14148, 0, 0), (13755, 0, 0), (13715, 0, 0), (14023, 0, 0), (13735,
  0, 0), (13776, 0, 0), (13158, 0, 0), (12724, 0, 0), (12518, 0, 0), (12601, 0, 0), (12704, 0, 0),
  (13281, 0, 0)]

theorem chunk2580 : resEqT (outerT3 2 1 1 10 903678150 903631391825056101 903633957420538765
  20621983806 20621983847 gs2580)
    904083699 904036473704620927 904039039594590131 20622432480 20622432520 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
