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

/-- Prime counts and logarithm checkpoints from `948985703` through `949389526`. -/
def gs2690 : List (ℕ × ℕ × ℕ) := [(23049, 20670928576, 20670928581), (22759, 0, 0), (23070, 0, 0),
  (22656, 0, 0), (22263, 0, 0), (22202, 0, 0), (22614, 0, 0), (22553, 0, 0), (22512, 0, 0), (23276,
  0, 0), (22781, 0, 0), (22511, 0, 0), (22036, 0, 0), (22409, 0, 0), (21726, 0, 0), (21499, 0, 0),
  (21912, 0, 0), (21995, 0, 0)]

theorem chunk2690 : resEqT (outerT3 2 1 1 10 948985703 948947141176657352 948949761902629319
  20670904276 20670904306 gs2690)
    949389526 949349380209856253 949352001396221971 20671329716 20671329746 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
