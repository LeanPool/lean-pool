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

/-- Prime counts and logarithm checkpoints from `851926488` through `852338316`. -/
def gs2454 : List (ℕ × ℕ × ℕ) := [(27378, 20563042933, 20563042938), (27444, 0, 0), (27778, 0, 0),
  (28554, 0, 0), (28736, 0, 0), (27580, 0, 0), (27492, 0, 0), (27300, 0, 0), (27180, 0, 0), (27392,
  0, 0), (26476, 0, 0), (26588, 0, 0), (26752, 0, 0), (27080, 0, 0), (28098, 0, 0)]

theorem chunk2454 : resEqT (outerT3 2 1 1 10 851926488 851898967210251079 851901466088208804
  20563010782 20563010814 gs2454)
    852338316 852310622625531088 852313122149104425 20563494073 20563494108 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
