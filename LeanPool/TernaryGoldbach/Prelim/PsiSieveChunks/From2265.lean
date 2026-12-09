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

/-- Prime counts and logarithm checkpoints from `773890952` through `774297219`. -/
def gs2265 : List (ℕ × ℕ × ℕ) := [(14573, 20466960361, 20466960366), (14225, 0, 0), (14552, 0, 0),
  (14839, 0, 0), (15167, 0, 0), (15207, 0, 0), (16252, 0, 0), (16046, 0, 0), (16027, 0, 0), (16128,
  0, 0), (16334, 0, 0), (16374, 0, 0), (16231, 0, 0), (16190, 0, 0), (16108, 0, 0), (15638, 0, 0),
  (15699, 0, 0), (15392, 0, 0), (15249, 0, 0), (15453, 0, 0), (15105, 0, 0), (15372, 0, 0), (16129,
  0, 0), (16108, 0, 0), (15679, 0, 0), (16190, 0, 0)]

theorem chunk2265 : resEqT (outerT3 2 1 1 10 773890952 773849887253089840 773852272672229638
  20466941513 20466941553 gs2265)
    774297219 774257368603112643 774259754425050123 20467466340 20467466382 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
