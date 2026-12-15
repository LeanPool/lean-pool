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

/-- Prime counts and logarithm checkpoints from `902464341` through `902869018`. -/
def gs2577 : List (ℕ × ℕ × ℕ) := [(13754, 20620654974, 20620654979), (13610, 0, 0), (13466, 0, 0),
  (12909, 0, 0), (12971, 0, 0), (12909, 0, 0), (13074, 0, 0), (13383, 0, 0), (13321, 0, 0), (12992,
  0, 0), (13218, 0, 0), (12806, 0, 0), (13136, 0, 0), (13177, 0, 0), (12971, 0, 0), (12600, 0, 0),
  (12146, 0, 0), (12373, 0, 0), (12105, 0, 0), (12352, 0, 0), (11548, 0, 0), (11239, 0, 0), (11177,
  0, 0), (10868, 0, 0), (10764, 0, 0), (11218, 0, 0), (11033, 0, 0), (11239, 0, 0), (11197, 0, 0),
  (11322, 0, 0), (11403, 0, 0), (11384, 0, 0), (11012, 0, 0)]

theorem chunk2577 : resEqT (outerT3 2 1 1 10 902464341 902418013526889279 902420578321278163
  20620639717 20620639755 gs2577)
    902869018 902819893411762728 902822458472869028 20621088026 20621088070 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
