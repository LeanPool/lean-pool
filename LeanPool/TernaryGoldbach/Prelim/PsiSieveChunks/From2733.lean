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

/-- Prime counts and logarithm checkpoints from `966758154` through `967185491`. -/
def gs2733 : List (ℕ × ℕ × ℕ) := [(28366, 20689488261, 20689488266), (29028, 0, 0), (29277, 0, 0),
  (28159, 0, 0), (28325, 0, 0), (28739, 0, 0), (28242, 0, 0), (28552, 0, 0), (28491, 0, 0), (28656,
  0, 0), (28160, 0, 0), (28615, 0, 0), (28449, 0, 0), (28139, 0, 0), (28139, 0, 0)]

theorem chunk2733 : resEqT (outerT3 2 1 1 10 966758154 966724334758466081 966726977728330653
  20689458909 20689458938 gs2733)
    967185491 967151265992524953 967153909570728347 20689900838 20689900870 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
