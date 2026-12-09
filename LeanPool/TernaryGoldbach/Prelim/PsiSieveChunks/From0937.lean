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

/-- Prime counts and logarithm checkpoints from `232664723` through `233067734`. -/
def gs937 : List (ℕ × ℕ × ℕ) := [(10943, 19265156048, 19265156053), (10289, 0, 0), (10288, 0, 0),
  (10384, 0, 0), (10481, 0, 0), (10867, 0, 0), (11213, 0, 0), (11521, 0, 0), (11753, 0, 0), (11541,
  0, 0), (11463, 0, 0), (11907, 0, 0), (11965, 0, 0), (12042, 0, 0), (11907, 0, 0), (12080, 0, 0),
  (11676, 0, 0), (11753, 0, 0), (12100, 0, 0), (12832, 0, 0), (12697, 0, 0), (12871, 0, 0), (12658,
  0, 0), (12447, 0, 0), (12813, 0, 0), (12986, 0, 0), (13295, 0, 0), (13179, 0, 0), (12832, 0, 0),
  (12274, 0, 0), (11927, 0, 0), (11753, 0, 0), (11099, 0, 0), (11175, 0, 0)]

theorem chunk937 : resEqT (outerT3 2 1 1 10 232664723 232645160052091582 232646499182809072
  19265108959 19265109080 gs937)
    233067734 233048685290393950 233050025493381141 19266839613 19266839737 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
