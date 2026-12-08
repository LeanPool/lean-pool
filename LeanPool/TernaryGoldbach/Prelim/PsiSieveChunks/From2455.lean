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

/-- Prime counts and logarithm checkpoints from `852338316` through `852751336`. -/
def gs2455 : List (ℕ × ℕ × ℕ) := [(27754, 20563526650, 20563526655), (27252, 0, 0), (27656, 0, 0),
  (27594, 0, 0), (27418, 0, 0), (27756, 0, 0), (27116, 0, 0), (26520, 0, 0), (26814, 0, 0), (27102,
  0, 0), (27154, 0, 0), (27884, 0, 0), (28206, 0, 0), (28294, 0, 0), (28500, 0, 0)]

theorem chunk2455 : resEqT (outerT3 2 1 1 10 852338316 852310622625531088 852313122149104425
  20563494073 20563494108 gs2455)
    852751336 852723254216485683 852725754388682706 20563978532 20563978565 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
