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

/-- Prime counts and logarithm checkpoints from `725663328` through `726071178`. -/
def gs2147 : List (ℕ × ℕ × ℕ) := [(23254, 20402628772, 20402628777), (23460, 0, 0), (23844, 0, 0),
  (22920, 0, 0), (23142, 0, 0), (23538, 0, 0), (23546, 0, 0), (23836, 0, 0), (24338, 0, 0), (24700,
  0, 0), (24602, 0, 0), (24478, 0, 0), (24452, 0, 0), (24300, 0, 0), (24252, 0, 0), (24588, 0, 0),
  (24600, 0, 0)]

theorem chunk2147 : resEqT (outerT3 2 1 1 10 725663328 725640349481437244 725642672315394353
  20402596711 20402596751 gs2147)
    726071178 726046937698274731 726049261191635998 20403158589 20403158629 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
