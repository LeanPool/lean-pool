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

/-- Prime counts and logarithm checkpoints from `904892183` through `905280228`. -/
def gs2583 : List (ℕ × ℕ × ℕ) := [(9632, 20623337002, 20623337007), (9363, 0, 0), (9755, 0, 0),
  (9446, 0, 0), (9673, 0, 0), (9611, 0, 0), (9322, 0, 0), (9177, 0, 0), (8766, 0, 0), (8992, 0, 0),
  (8971, 0, 0), (9178, 0, 0), (8848, 0, 0), (8662, 0, 0), (8559, 0, 0), (8518, 0, 0), (8187, 0, 0),
  (8333, 0, 0), (8022, 0, 0), (8374, 0, 0), (8971, 0, 0), (9343, 0, 0), (9817, 0, 0), (9652, 0, 0),
  (10086, 0, 0), (9941, 0, 0), (9610, 0, 0), (9941, 0, 0), (9838, 0, 0), (10044, 0, 0), (10436, 0,
  0), (10766, 0, 0), (11199, 0, 0), (11653, 0, 0), (11797, 0, 0), (11116, 0, 0), (10972, 0, 0),
  (10993, 0, 0), (11199, 0, 0), (11282, 0, 0)]

theorem chunk2583 : resEqT (outerT3 2 1 1 10 904892183 904841652483404971 904844218902455984
  20623326336 20623326384 gs2583)
    905280228 905231169206453273 905233735830526770 20623755074 20623755123 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
