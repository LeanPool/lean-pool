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

/-- Prime counts and logarithm checkpoints from `826629190` through `827053306`. -/
def gs2393 : List (ℕ × ℕ × ℕ) := [(27686, 20532900262, 20532900267), (28176, 0, 0), (28236, 0, 0),
  (27408, 0, 0), (27346, 0, 0), (27788, 0, 0), (28810, 0, 0), (28886, 0, 0), (29037, 0, 0), (28768,
  0, 0), (28745, 0, 0), (28504, 0, 0), (28518, 0, 0), (28214, 0, 0), (27994, 0, 0)]

theorem chunk2393 : resEqT (outerT3 2 1 1 10 826629190 826601366687558657 826603826566977459
  20532866756 20532866791 gs2393)
    827053306 827025724397390569 827028184984091862 20533379690 20533379725 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
