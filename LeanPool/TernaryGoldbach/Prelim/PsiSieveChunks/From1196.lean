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

/-- Prime counts and logarithm checkpoints from `337638185` through `338041769`. -/
def gs1196 : List (ℕ × ℕ × ℕ) := [(13767, 19637526193, 19637526198), (13138, 0, 0), (12844, 0, 0),
  (12667, 0, 0), (12647, 0, 0), (12196, 0, 0), (12411, 0, 0), (12059, 0, 0), (11979, 0, 0), (12275,
  0, 0), (12117, 0, 0), (12038, 0, 0), (11705, 0, 0), (11666, 0, 0), (11842, 0, 0), (12176, 0, 0),
  (12884, 0, 0), (13020, 0, 0), (13198, 0, 0), (12824, 0, 0), (12491, 0, 0), (11960, 0, 0), (11862,
  0, 0), (11607, 0, 0), (11921, 0, 0), (12157, 0, 0), (12550, 0, 0), (12569, 0, 0), (11843, 0, 0),
  (11253, 0, 0), (11136, 0, 0), (11057, 0, 0), (11725, 0, 0)]

theorem chunk1196 : resEqT (outerT3 2 1 1 10 337638185 337615202597527963 337616819902773826
  19637485380 19637485463 gs1196)
    338041769 338016310088112464 338017928135004571 19638679983 19638680062 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
