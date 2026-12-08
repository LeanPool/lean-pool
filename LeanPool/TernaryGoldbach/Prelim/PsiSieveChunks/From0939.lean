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

/-- Prime counts and logarithm checkpoints from `233472054` through `233833589`. -/
def gs939 : List (ℕ × ℕ × ℕ) := [(8690, 19268610162, 19268610167), (8614, 0, 0), (8671, 0, 0),
  (9038, 0, 0), (8729, 0, 0), (8730, 0, 0), (8305, 0, 0), (8768, 0, 0), (8787, 0, 0), (9096, 0, 0),
  (8960, 0, 0), (9231, 0, 0), (9692, 0, 0), (9751, 0, 0), (9635, 0, 0), (10021, 0, 0), (10233, 0,
  0), (10309, 0, 0), (10368, 0, 0), (10117, 0, 0), (9828, 0, 0), (9770, 0, 0), (9520, 0, 0), (10020,
  0, 0), (9270, 0, 0), (9153, 0, 0), (8711, 0, 0), (8286, 0, 0), (8614, 0, 0), (8460, 0, 0), (8383,
  0, 0), (8691, 0, 0), (9154, 0, 0), (8692, 0, 0), (8460, 0, 0), (8614, 0, 0), (8267, 0, 0), (7824,
  0, 0), (8017, 0, 0), (8056, 0, 0)]

theorem chunk939 : resEqT (outerT3 2 1 1 10 233472054 233450185298899198 233451526412455693
  19268572888 19268573004 gs939)
    233833589 233810810693125281 233812152535451838 19270120210 19270120312 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
