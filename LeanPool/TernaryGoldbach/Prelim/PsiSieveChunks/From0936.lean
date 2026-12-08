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

/-- Prime counts and logarithm checkpoints from `232256662` through `232664723`. -/
def gs936 : List (ℕ × ℕ × ℕ) := [(12387, 19263406949, 19263406954), (12484, 0, 0), (12310, 0, 0),
  (12137, 0, 0), (11828, 0, 0), (12041, 0, 0), (12464, 0, 0), (12137, 0, 0), (11925, 0, 0), (11809,
  0, 0), (11964, 0, 0), (12002, 0, 0), (11945, 0, 0), (11559, 0, 0), (11463, 0, 0), (11405, 0, 0),
  (11790, 0, 0), (12253, 0, 0), (11848, 0, 0), (11829, 0, 0), (11695, 0, 0), (10904, 0, 0), (11135,
  0, 0), (11290, 0, 0), (11386, 0, 0), (11560, 0, 0), (11713, 0, 0), (11194, 0, 0), (10847, 0, 0),
  (11039, 0, 0), (11213, 0, 0), (10905, 0, 0), (11232, 0, 0), (11232, 0, 0), (11136, 0, 0)]

theorem chunk936 : resEqT (outerT3 2 1 1 10 232256662 232238569710458796 232239907779879638
  19263353551 19263353687 gs936)
    232664723 232645160052091582 232646499182809072 19265108959 19265109080 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
