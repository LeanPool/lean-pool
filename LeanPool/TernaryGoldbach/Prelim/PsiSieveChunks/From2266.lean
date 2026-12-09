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

/-- Prime counts and logarithm checkpoints from `774297219` through `774702699`. -/
def gs2266 : List (ℕ × ℕ × ℕ) := [(15801, 20467486766, 20467486771), (15577, 0, 0), (15535, 0, 0),
  (15392, 0, 0), (15802, 0, 0), (15822, 0, 0), (15699, 0, 0), (16538, 0, 0), (16211, 0, 0), (15986,
  0, 0), (15310, 0, 0), (15270, 0, 0), (15781, 0, 0), (14983, 0, 0), (15699, 0, 0), (15659, 0, 0),
  (15679, 0, 0), (16067, 0, 0), (16048, 0, 0), (15679, 0, 0), (15105, 0, 0), (15352, 0, 0), (14778,
  0, 0), (15311, 0, 0), (15392, 0, 0), (15004, 0, 0)]

theorem chunk2266 : resEqT (outerT3 2 1 1 10 774297219 774257368603112643 774259754425050123
  20467466340 20467466382 gs2266)
    774702699 774661646960899861 774664033181144422 20467989879 20467989920 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
