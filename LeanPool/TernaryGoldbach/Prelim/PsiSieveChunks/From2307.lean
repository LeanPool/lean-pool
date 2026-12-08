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

/-- Prime counts and logarithm checkpoints from `791068877` through `791493796`. -/
def gs2307 : List (ℕ × ℕ × ℕ) := [(27128, 20488929888, 20488929893), (26924, 0, 0), (26268, 0, 0),
  (26370, 0, 0), (26268, 0, 0), (26862, 0, 0), (26923, 0, 0), (27149, 0, 0), (26985, 0, 0), (26781,
  0, 0), (26596, 0, 0), (25633, 0, 0), (25530, 0, 0), (26904, 0, 0), (26350, 0, 0), (26248, 0, 0)]

theorem chunk2307 : resEqT (outerT3 2 1 1 10 791068877 791039754031897801 791042158289838700
  20488895581 20488895617 gs2307)
    791493796 791464289174819952 791466694128668912 20489432580 20489432615 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
