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

/-- Prime counts and logarithm checkpoints from `925947667` through `926357431`. -/
def gs2634 : List (ℕ × ℕ × ℕ) := [(29195, 20646359803, 20646359808), (28700, 0, 0), (28843, 0, 0),
  (28741, 0, 0), (29381, 0, 0), (29670, 0, 0), (29030, 0, 0), (28514, 0, 0), (28844, 0, 0), (29071,
  0, 0), (29464, 0, 0), (29402, 0, 0), (30083, 0, 0), (30826, 0, 0)]

theorem chunk2634 : resEqT (outerT3 2 1 1 10 925947667 925916003931404673 925918597759734534
  20646328260 20646328291 gs2634)
    926357431 926326746080778938 926329340538359449 20646770697 20646770727 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
