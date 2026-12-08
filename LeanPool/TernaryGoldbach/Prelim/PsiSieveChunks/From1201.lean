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

/-- Prime counts and logarithm checkpoints from `339664618` through `340072587`. -/
def gs1201 : List (ℕ × ℕ × ℕ) := [(11394, 19643502813, 19643502818), (10903, 0, 0), (11099, 0, 0),
  (11256, 0, 0), (11924, 0, 0), (11591, 0, 0), (12179, 0, 0), (12023, 0, 0), (11689, 0, 0), (11767,
  0, 0), (11905, 0, 0), (11944, 0, 0), (11787, 0, 0), (12337, 0, 0), (11983, 0, 0), (12200, 0, 0),
  (12180, 0, 0), (12278, 0, 0), (12416, 0, 0), (12258, 0, 0), (12239, 0, 0), (12239, 0, 0), (12337,
  0, 0), (12102, 0, 0), (12455, 0, 0), (12553, 0, 0), (12141, 0, 0), (12161, 0, 0), (11630, 0, 0),
  (11787, 0, 0), (12004, 0, 0), (12141, 0, 0), (12396, 0, 0), (12671, 0, 0)]

theorem chunk1201 : resEqT (outerT3 2 1 1 10 339664618 339639152417605383 339640773387410881
  19643469230 19643469313 gs1201)
    340072587 340048475529815740 340050097236777029 19644669605 19644669685 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
