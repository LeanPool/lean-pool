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

/-- Prime counts and logarithm checkpoints from `949389526` through `949790442`. -/
def gs2691 : List (ℕ × ℕ × ℕ) := [(21478, 20671352352, 20671352357), (21582, 0, 0), (21436, 0, 0),
  (21913, 0, 0), (22098, 0, 0), (22140, 0, 0), (22305, 0, 0), (22161, 0, 0), (22388, 0, 0), (22222,
  0, 0), (22450, 0, 0), (22843, 0, 0), (22905, 0, 0), (22967, 0, 0), (23256, 0, 0), (22885, 0, 0),
  (21974, 0, 0), (21913, 0, 0)]

theorem chunk2691 : resEqT (outerT3 2 1 1 10 949389526 949349380209856253 949352001396221971
  20671329716 20671329746 gs2691)
    949790442 949750449202697096 949753070844640493 20671751918 20671751945 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
