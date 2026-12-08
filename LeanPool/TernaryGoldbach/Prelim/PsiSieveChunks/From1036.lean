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

/-- Prime counts and logarithm checkpoints from `272333259` through `272742784`. -/
def gs1036 : List (ℕ × ℕ × ℕ) := [(11479, 19422579238, 19422579243), (11791, 0, 0), (11673, 0, 0),
  (12024, 0, 0), (11984, 0, 0), (12062, 0, 0), (11985, 0, 0), (12023, 0, 0), (12102, 0, 0), (12878,
  0, 0), (12470, 0, 0), (12295, 0, 0), (12005, 0, 0), (12470, 0, 0), (13092, 0, 0), (12859, 0, 0),
  (12878, 0, 0), (12859, 0, 0), (12723, 0, 0), (12354, 0, 0), (12568, 0, 0), (13422, 0, 0), (13714,
  0, 0), (13889, 0, 0), (14452, 0, 0), (14277, 0, 0), (13811, 0, 0), (13811, 0, 0), (13559, 0, 0),
  (13384, 0, 0), (13500, 0, 0), (13132, 0, 0)]

theorem chunk1036 : resEqT (outerT3 2 1 1 10 272333259 272311733948828243 272313185553060688
  19422537039 19422537140 gs1036)
    272742784 272723079818744866 272724532421865625 19424039672 19424039780 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
