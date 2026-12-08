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

/-- Prime counts and logarithm checkpoints from `895958924` through `896370426`. -/
def gs2561 : List (ℕ × ℕ × ℕ) := [(17955, 20613425163, 20613425168), (17666, 0, 0), (17975, 0, 0),
  (17914, 0, 0), (17873, 0, 0), (17315, 0, 0), (17296, 0, 0), (16821, 0, 0), (16409, 0, 0), (16883,
  0, 0), (17151, 0, 0), (17295, 0, 0), (16987, 0, 0), (16532, 0, 0), (16925, 0, 0), (17007, 0, 0),
  (17501, 0, 0), (16925, 0, 0), (17006, 0, 0), (17317, 0, 0), (17068, 0, 0), (17028, 0, 0), (16533,
  0, 0), (16120, 0, 0)]

theorem chunk2561 : resEqT (outerT3 2 1 1 10 895958924 895917013946377742 895919573378404504
  20613405107 20613405145 gs2561)
    896370426 896326421150992691 896328980963710437 20613864287 20613864327 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
