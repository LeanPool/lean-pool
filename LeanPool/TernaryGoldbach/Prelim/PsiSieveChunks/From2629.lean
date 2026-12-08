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

/-- Prime counts and logarithm checkpoints from `923858061` through `924275791`. -/
def gs2629 : List (ℕ × ℕ × ℕ) := [(27252, 20644098499, 20644098504), (28180, 0, 0), (28365, 0, 0),
  (27479, 0, 0), (27829, 0, 0), (28118, 0, 0), (28119, 0, 0), (28139, 0, 0), (27891, 0, 0), (27396,
  0, 0), (27334, 0, 0), (27582, 0, 0), (27540, 0, 0), (28387, 0, 0), (28119, 0, 0)]

theorem chunk2629 : resEqT (outerT3 2 1 1 10 923858061 923824522950027671 923827113681983895
  20644068990 20644069019 gs2629)
    924275791 924243333455805290 924245924799532634 20644521043 20644521074 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
