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

/-- Prime counts and logarithm checkpoints from `206079175` through `206483443`. -/
def gs869 : List (ℕ × ℕ × ℕ) := [(10530, 19143822091, 19143822096), (10740, 0, 0), (10855, 0, 0),
  (10435, 0, 0), (10510, 0, 0), (10683, 0, 0), (10684, 0, 0), (10549, 0, 0), (10606, 0, 0), (10492,
  0, 0), (10396, 0, 0), (10147, 0, 0), (10090, 0, 0), (10492, 0, 0), (10530, 0, 0), (10645, 0, 0),
  (10971, 0, 0), (11143, 0, 0), (11277, 0, 0), (11277, 0, 0), (10702, 0, 0), (11316, 0, 0), (11392,
  0, 0), (11258, 0, 0), (11047, 0, 0), (10531, 0, 0), (11468, 0, 0), (11488, 0, 0), (11411, 0, 0),
  (11603, 0, 0), (11469, 0, 0), (11067, 0, 0), (11124, 0, 0), (11239, 0, 0), (11584, 0, 0), (11373,
  0, 0), (11144, 0, 0)]

theorem chunk869 : resEqT (outerT3 2 1 1 10 206079175 206060994372655191 206062263130158054
  19143770929 19143771069 gs869)
    206483443 206465790416260096 206467060296488469 19145730718 19145730861 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
