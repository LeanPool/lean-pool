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

/-- Prime counts and logarithm checkpoints from `895133576` through `895543328`. -/
def gs2559 : List (ℕ × ℕ × ℕ) := [(17686, 20612503267, 20612503272), (17810, 0, 0), (18139, 0, 0),
  (18222, 0, 0), (17336, 0, 0), (18201, 0, 0), (18037, 0, 0), (18346, 0, 0), (17995, 0, 0), (18532,
  0, 0), (18387, 0, 0), (18428, 0, 0), (17893, 0, 0), (18820, 0, 0), (17789, 0, 0), (17542, 0, 0),
  (16944, 0, 0), (17068, 0, 0), (17481, 0, 0), (17150, 0, 0), (17315, 0, 0), (17275, 0, 0), (17356,
  0, 0)]

theorem chunk2559 : resEqT (outerT3 2 1 1 10 895133576 895091424680609286 895093983325721955
  20612483495 20612483529 gs2559)
    895543328 895500854781750982 895503413822720969 20612941142 20612941180 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
