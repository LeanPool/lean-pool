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

/-- Prime counts and logarithm checkpoints from `331916244` through `332322734`. -/
def gs1182 : List (ℕ × ℕ × ℕ) := [(12401, 19620430577, 19620430582), (12617, 0, 0), (12597, 0, 0),
  (12126, 0, 0), (12479, 0, 0), (12460, 0, 0), (12852, 0, 0), (12538, 0, 0), (11989, 0, 0), (12264,
  0, 0), (11890, 0, 0), (11989, 0, 0), (12107, 0, 0), (12048, 0, 0), (11616, 0, 0), (11675, 0, 0),
  (11675, 0, 0), (11244, 0, 0), (11145, 0, 0), (11401, 0, 0), (11636, 0, 0), (11773, 0, 0), (11989,
  0, 0), (11930, 0, 0), (12088, 0, 0), (11695, 0, 0), (11204, 0, 0), (11263, 0, 0), (11656, 0, 0),
  (11930, 0, 0), (11813, 0, 0), (12441, 0, 0), (12068, 0, 0), (11891, 0, 0)]

theorem chunk1182 : resEqT (outerT3 2 1 1 10 331916244 331892208292116553 331893813761896456
  19620393181 19620393259 gs1182)
    332322734 332297774098477770 332299380313909490 19621617106 19621617182 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
