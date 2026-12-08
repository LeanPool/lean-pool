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

/-- Prime counts and logarithm checkpoints from `362918400` through `363325614`. -/
def gs1258 : List (ℕ × ℕ × ℕ) := [(11196, 19709719421, 19709719426), (11274, 0, 0), (10841, 0, 0),
  (10940, 0, 0), (10585, 0, 0), (10998, 0, 0), (11117, 0, 0), (10723, 0, 0), (10762, 0, 0), (11117,
  0, 0), (11491, 0, 0), (11354, 0, 0), (11669, 0, 0), (11905, 0, 0), (12280, 0, 0), (11867, 0, 0),
  (11846, 0, 0), (11255, 0, 0), (11413, 0, 0), (11708, 0, 0), (11532, 0, 0), (11984, 0, 0), (11985,
  0, 0), (12260, 0, 0), (12517, 0, 0), (12891, 0, 0), (13502, 0, 0), (13858, 0, 0), (13344, 0, 0),
  (13109, 0, 0), (13049, 0, 0), (13443, 0, 0), (13582, 0, 0), (13817, 0, 0)]

theorem chunk1258 : resEqT (outerT3 2 1 1 10 362918400 362891495530925961 362893166820888710
  19709688538 19709688614 gs1258)
    363325614 363301330424852423 363303002405903486 19710809960 19710810034 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
