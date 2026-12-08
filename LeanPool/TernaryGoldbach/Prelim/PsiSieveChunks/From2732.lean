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

/-- Prime counts and logarithm checkpoints from `966336701` through `966758154`. -/
def gs2732 : List (ℕ × ℕ × ℕ) := [(28283, 20689052149, 20689052154), (29193, 0, 0), (28531, 0, 0),
  (28097, 0, 0), (27890, 0, 0), (27786, 0, 0), (27497, 0, 0), (27828, 0, 0), (27455, 0, 0), (27766,
  0, 0), (28242, 0, 0), (27849, 0, 0), (28366, 0, 0), (27869, 0, 0), (28801, 0, 0)]

theorem chunk2732 : resEqT (outerT3 2 1 1 10 966336701 966302812455708069 966305454832881895
  20689022866 20689022896 gs2732)
    966758154 966724334758466081 966726977728330653 20689458909 20689458938 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
