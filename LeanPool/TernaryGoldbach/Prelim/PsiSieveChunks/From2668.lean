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

/-- Prime counts and logarithm checkpoints from `939981846` through `940388706`. -/
def gs2668 : List (ℕ × ℕ × ℕ) := [(19402, 20661391758, 20661391763), (18162, 0, 0), (17935, 0, 0),
  (18740, 0, 0), (19050, 0, 0), (19154, 0, 0), (19319, 0, 0), (18555, 0, 0), (18286, 0, 0), (18410,
  0, 0), (18080, 0, 0), (17955, 0, 0), (18018, 0, 0), (18141, 0, 0), (18823, 0, 0), (18638, 0, 0),
  (18162, 0, 0), (18265, 0, 0), (18411, 0, 0), (18369, 0, 0), (18224, 0, 0), (18761, 0, 0)]

theorem chunk2668 : resEqT (outerT3 2 1 1 10 939981846 939939930134274922 939942541513763050
  20661371103 20661371136 gs2668)
    940388706 940345868160352064 940348479926761754 20661803847 20661803880 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
