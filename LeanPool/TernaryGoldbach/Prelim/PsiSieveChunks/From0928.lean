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

/-- Prime counts and logarithm checkpoints from `229041164` through `229443675`. -/
def gs928 : List (ℕ × ℕ × ℕ) := [(11512, 19249462559, 19249462564), (11762, 0, 0), (11531, 0, 0),
  (10973, 0, 0), (11127, 0, 0), (10916, 0, 0), (10819, 0, 0), (11223, 0, 0), (10915, 0, 0), (10550,
  0, 0), (10549, 0, 0), (10916, 0, 0), (11262, 0, 0), (10704, 0, 0), (10665, 0, 0), (11166, 0, 0),
  (10780, 0, 0), (10800, 0, 0), (10531, 0, 0), (9953, 0, 0), (9530, 0, 0), (9452, 0, 0), (9299, 0,
  0), (9010, 0, 0), (9279, 0, 0), (9299, 0, 0), (9183, 0, 0), (9067, 0, 0), (8972, 0, 0), (9144, 0,
  0), (9338, 0, 0), (9010, 0, 0), (9010, 0, 0), (9337, 0, 0), (9048, 0, 0), (8779, 0, 0), (9357, 0,
  0), (9029, 0, 0), (9261, 0, 0), (9453, 0, 0)]

theorem chunk928 : resEqT (outerT3 2 1 1 10 229041164 229022408296770132 229023738112253471
  19249412241 19249412363 gs928)
    229443675 229422602147430287 229423932884029458 19251168071 19251168191 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
