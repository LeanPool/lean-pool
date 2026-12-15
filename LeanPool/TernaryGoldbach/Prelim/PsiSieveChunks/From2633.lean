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

/-- Prime counts and logarithm checkpoints from `925546976` through `925947667`. -/
def gs2633 : List (ℕ × ℕ × ℕ) := [(26490, 20645924064, 20645924069), (27336, 0, 0), (27687, 0, 0),
  (27955, 0, 0), (28038, 0, 0), (27832, 0, 0), (28575, 0, 0), (28926, 0, 0), (29216, 0, 0), (29566,
  0, 0), (29876, 0, 0), (30020, 0, 0), (29546, 0, 0), (29628, 0, 0)]

theorem chunk2633 : resEqT (outerT3 2 1 1 10 925546976 925512620519136156 925515213742443149
  20645895429 20645895461 gs2633)
    925947667 925916003931404673 925918597759734534 20646328260 20646328291 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
