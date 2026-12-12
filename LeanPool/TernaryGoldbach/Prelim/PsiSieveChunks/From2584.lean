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

/-- Prime counts and logarithm checkpoints from `905280228` through `905686389`. -/
def gs2584 : List (ℕ × ℕ × ℕ) := [(11116, 20623767374, 20623767379), (11530, 0, 0), (11714, 0, 0),
  (11529, 0, 0), (11715, 0, 0), (11508, 0, 0), (12045, 0, 0), (12870, 0, 0), (11941, 0, 0), (11983,
  0, 0), (11839, 0, 0), (11983, 0, 0), (11797, 0, 0), (12189, 0, 0), (12024, 0, 0), (12169, 0, 0),
  (12375, 0, 0), (12560, 0, 0), (12684, 0, 0), (12911, 0, 0), (13117, 0, 0), (13448, 0, 0), (13963,
  0, 0), (14499, 0, 0), (14664, 0, 0), (15242, 0, 0), (14478, 0, 0), (13819, 0, 0), (13179, 0, 0),
  (13241, 0, 0), (13035, 0, 0), (12994, 0, 0)]

theorem chunk2584 : resEqT (outerT3 2 1 1 10 905280228 905231169206453273 905233735830526770
  20623755074 20623755123 gs2584)
    905686389 905639173234604554 905641740138132515 20624203634 20624203680 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
