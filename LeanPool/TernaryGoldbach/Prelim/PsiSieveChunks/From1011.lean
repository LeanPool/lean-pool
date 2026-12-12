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

/-- Prime counts and logarithm checkpoints from `262144450` through `262555296`. -/
def gs1011 : List (ℕ × ℕ × ℕ) := [(12830, 19384455184, 19384455189), (12402, 0, 0), (12826, 0, 0),
  (12348, 0, 0), (11520, 0, 0), (11406, 0, 0), (11390, 0, 0), (11826, 0, 0), (11554, 0, 0), (11850,
  0, 0), (11664, 0, 0), (11676, 0, 0), (11466, 0, 0), (11358, 0, 0), (10964, 0, 0), (11242, 0, 0),
  (11300, 0, 0), (11238, 0, 0), (11518, 0, 0), (11394, 0, 0), (11288, 0, 0), (11506, 0, 0), (11096,
  0, 0), (10900, 0, 0), (10904, 0, 0), (11040, 0, 0), (11154, 0, 0), (11142, 0, 0), (10936, 0, 0),
  (10824, 0, 0), (10590, 0, 0), (10494, 0, 0), (11130, 0, 0), (11412, 0, 0), (11564, 0, 0), (11094,
  0, 0)]

theorem chunk1011 : resEqT (outerT3 2 1 1 10 262144450 262132007998405727 262133431887298256
  19384406189 19384406303 gs1011)
    262555296 262544388636935236 262545813454158433 19385972214 19385972319 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
