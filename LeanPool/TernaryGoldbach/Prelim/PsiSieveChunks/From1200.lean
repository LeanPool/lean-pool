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

/-- Prime counts and logarithm checkpoints from `339259109` through `339664618`. -/
def gs1200 : List (ℕ × ℕ × ℕ) := [(12670, 19642312050, 19642312055), (12101, 0, 0), (11982, 0, 0),
  (12041, 0, 0), (11924, 0, 0), (12297, 0, 0), (12631, 0, 0), (12395, 0, 0), (12552, 0, 0), (12454,
  0, 0), (12395, 0, 0), (11865, 0, 0), (11806, 0, 0), (11550, 0, 0), (11590, 0, 0), (11649, 0, 0),
  (11531, 0, 0), (11924, 0, 0), (11983, 0, 0), (12022, 0, 0), (12061, 0, 0), (12140, 0, 0), (11590,
  0, 0), (11905, 0, 0), (11766, 0, 0), (11807, 0, 0), (11727, 0, 0), (11080, 0, 0), (11570, 0, 0),
  (11630, 0, 0), (11688, 0, 0), (11865, 0, 0), (11689, 0, 0), (11629, 0, 0)]

theorem chunk1200 : resEqT (outerT3 2 1 1 10 339259109 339234941750636890 339236561996098020
  19642274665 19642274745 gs1200)
    339664618 339639152417605383 339640773387410881 19643469230 19643469313 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
