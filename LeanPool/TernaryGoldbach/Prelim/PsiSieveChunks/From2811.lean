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

/-- Prime counts and logarithm checkpoints from `999088900` through `999516586`. -/
def gs2811 : List (ℕ × ℕ × ℕ) := [(28280, 20722382625, 20722382630), (28332, 0, 0), (28686, 0, 0),
  (28774, 0, 0), (28560, 0, 0), (28598, 0, 0), (28366, 0, 0), (28784, 0, 0), (28392, 0, 0), (28728,
  0, 0), (27876, 0, 0), (28746, 0, 0), (28320, 0, 0), (28308, 0, 0), (28936, 0, 0)]

theorem chunk2811 : resEqT (outerT3 2 1 1 10 999088900 999061510247057972 999064196833045160
  20722354307 20722354336 gs2811)
    999516586 999488104746447205 999490791920163086 20722782290 20722782322 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
