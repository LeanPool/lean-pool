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

/-- Prime counts and logarithm checkpoints from `835801608` through `836212680`. -/
def gs2415 : List (ℕ × ℕ × ℕ) := [(26610, 20543933667, 20543933672), (26650, 0, 0), (27252, 0, 0),
  (26916, 0, 0), (27420, 0, 0), (27626, 0, 0), (28474, 0, 0), (28572, 0, 0), (28278, 0, 0), (27860,
  0, 0), (27636, 0, 0), (27144, 0, 0), (26806, 0, 0), (26774, 0, 0), (27054, 0, 0)]

theorem chunk2415 : resEqT (outerT3 2 1 1 10 835801608 835775531761581118 835778006646105129
  20543901814 20543901850 gs2415)
    836212680 836186024064071798 836188499604271647 20544393525 20544393558 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
