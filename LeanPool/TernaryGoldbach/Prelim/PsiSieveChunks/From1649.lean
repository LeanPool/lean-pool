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

/-- Prime counts and logarithm checkpoints from `521473633` through `521884033`. -/
def gs1649 : List (ℕ × ℕ × ℕ) := [(10377, 20072189168, 20072189173), (10358, 0, 0), (10037, 0, 0),
  (10116, 0, 0), (9856, 0, 0), (9776, 0, 0), (9856, 0, 0), (10699, 0, 0), (10338, 0, 0), (10157, 0,
  0), (10398, 0, 0), (9835, 0, 0), (10499, 0, 0), (10920, 0, 0), (11080, 0, 0), (11081, 0, 0),
  (10438, 0, 0), (10137, 0, 0), (9615, 0, 0), (10318, 0, 0), (10076, 0, 0), (10017, 0, 0), (10037,
  0, 0), (10478, 0, 0), (10639, 0, 0), (10880, 0, 0), (10980, 0, 0), (11663, 0, 0), (11442, 0, 0),
  (11522, 0, 0), (11402, 0, 0), (11482, 0, 0), (12044, 0, 0), (12225, 0, 0), (12847, 0, 0), (12346,
  0, 0), (12305, 0, 0), (12124, 0, 0)]

theorem chunk1649 : resEqT (outerT3 2 1 1 10 521473633 521438339310025105 521440327736797944
  20072169241 20072169303 gs1649)
    521884033 521850549258658914 521852538113637608 20072955934 20072955992 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
