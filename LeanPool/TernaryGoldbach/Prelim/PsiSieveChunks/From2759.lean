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

/-- Prime counts and logarithm checkpoints from `977565172` through `977977068`. -/
def gs2759 : List (ℕ × ℕ × ℕ) := [(26291, 20700602411, 20700602416), (26746, 0, 0), (26228, 0, 0),
  (25546, 0, 0), (25918, 0, 0), (26477, 0, 0), (25794, 0, 0), (25235, 0, 0), (25690, 0, 0), (24987,
  0, 0), (24862, 0, 0), (25298, 0, 0), (25442, 0, 0), (26022, 0, 0), (25628, 0, 0), (25732, 0, 0)]

theorem chunk2759 : resEqT (outerT3 2 1 1 10 977565172 977528931370308724 977531589403523422
  20700575504 20700575534 gs2759)
    977977068 977940586950765449 977943245508016106 20700996765 20700996796 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
