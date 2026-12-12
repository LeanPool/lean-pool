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

/-- Prime counts and logarithm checkpoints from `902060271` through `902464341`. -/
def gs2576 : List (ℕ × ℕ × ℕ) := [(16455, 20620210134, 20620210139), (16208, 0, 0), (15445, 0, 0),
  (16064, 0, 0), (16208, 0, 0), (16332, 0, 0), (16393, 0, 0), (16580, 0, 0), (15754, 0, 0), (15610,
  0, 0), (14785, 0, 0), (14126, 0, 0), (14146, 0, 0), (14703, 0, 0), (14435, 0, 0), (14599, 0, 0),
  (14270, 0, 0), (14579, 0, 0), (14456, 0, 0), (14270, 0, 0), (13486, 0, 0), (13919, 0, 0), (13837,
  0, 0), (14167, 0, 0), (14744, 0, 0), (14311, 0, 0), (14188, 0, 0)]

theorem chunk2576 : resEqT (outerT3 2 1 1 10 902060271 902016657912417501 902019222382445142
  20620191876 20620191913 gs2576)
    902464341 902418013526889279 902420578321278163 20620639717 20620639755 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
