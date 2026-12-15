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

/-- Prime counts and logarithm checkpoints from `738071076` through `738472421`. -/
def gs2177 : List (ℕ × ℕ × ℕ) := [(21462, 20419579762, 20419579767), (21870, 0, 0), (22217, 0, 0),
  (22565, 0, 0), (21972, 0, 0), (21748, 0, 0), (22442, 0, 0), (22524, 0, 0), (22217, 0, 0), (21483,
  0, 0), (22238, 0, 0), (22626, 0, 0), (22871, 0, 0), (23014, 0, 0), (22667, 0, 0), (22463, 0, 0),
  (22381, 0, 0), (22585, 0, 0)]

theorem chunk2177 : resEqT (outerT3 2 1 1 10 738071076 738038203557459032 738040546098660778
  20419550669 20419550706 gs2177)
    738472421 738440739213694155 738443082350778289 20420094297 20420094334 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
