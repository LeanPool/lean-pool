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

/-- Prime counts and logarithm checkpoints from `920542810` through `920949528`. -/
def gs2621 : List (ℕ × ℕ × ℕ) := [(29610, 20640506228, 20640506233), (29678, 0, 0), (29680, 0, 0),
  (29604, 0, 0), (29988, 0, 0), (29490, 0, 0), (29780, 0, 0), (29106, 0, 0), (28936, 0, 0), (29006,
  0, 0), (28168, 0, 0), (27980, 0, 0), (27774, 0, 0), (27918, 0, 0)]

theorem chunk2621 : resEqT (outerT3 2 1 1 10 920542810 920514743695866706 920517329363544168
  20640474048 20640474079 gs2621)
    920949528 920922046236347051 920924632527304606 20640915777 20640915808 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
