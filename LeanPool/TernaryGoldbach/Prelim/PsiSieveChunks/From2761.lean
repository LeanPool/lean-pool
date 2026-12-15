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

/-- Prime counts and logarithm checkpoints from `978398744` through `978818483`. -/
def gs2761 : List (ℕ × ℕ × ℕ) := [(24159, 20701452548, 20701452553), (24843, 0, 0), (25381, 0, 0),
  (25339, 0, 0), (25257, 0, 0), (25381, 0, 0), (25670, 0, 0), (26271, 0, 0), (25961, 0, 0), (25464,
  0, 0), (26002, 0, 0), (24677, 0, 0), (23932, 0, 0), (23435, 0, 0), (22856, 0, 0), (22483, 0, 0),
  (22628, 0, 0)]

theorem chunk2761 : resEqT (outerT3 2 1 1 10 978398744 978360345183081021 978363004255151593
  20701427843 20701427874 gs2761)
    978818483 978778932111913723 978781591695627457 20701856757 20701856789 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
