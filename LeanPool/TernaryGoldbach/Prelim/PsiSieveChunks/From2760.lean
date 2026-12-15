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

/-- Prime counts and logarithm checkpoints from `977977068` through `978398744`. -/
def gs2760 : List (ℕ × ℕ × ℕ) := [(26064, 20701023428, 20701023433), (25773, 0, 0), (25194, 0, 0),
  (25318, 0, 0), (25070, 0, 0), (25401, 0, 0), (25650, 0, 0), (24821, 0, 0), (24366, 0, 0), (24553,
  0, 0), (24428, 0, 0), (24118, 0, 0), (24407, 0, 0), (24718, 0, 0), (23953, 0, 0), (23807, 0, 0),
  (24035, 0, 0)]

theorem chunk2760 : resEqT (outerT3 2 1 1 10 977977068 977940586950765449 977943245508016106
  20700996765 20700996796 gs2760)
    978398744 978360345183081021 978363004255151593 20701427843 20701427874 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
