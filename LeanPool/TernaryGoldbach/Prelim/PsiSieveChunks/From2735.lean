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

/-- Prime counts and logarithm checkpoints from `967595871` through `968011495`. -/
def gs2735 : List (ℕ × ℕ × ℕ) := [(26423, 20690352374, 20690352379), (26712, 0, 0), (26546, 0, 0),
  (26464, 0, 0), (27312, 0, 0), (27375, 0, 0), (28139, 0, 0), (28140, 0, 0), (29134, 0, 0), (28512,
  0, 0), (28078, 0, 0), (28202, 0, 0), (27975, 0, 0), (28099, 0, 0), (28513, 0, 0)]

theorem chunk2735 : resEqT (outerT3 2 1 1 10 967595871 967560081652589478 967562725790224111
  20690325054 20690325085 gs2735)
    968011495 967978092334872030 967980737051671758 20690754506 20690754535 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
