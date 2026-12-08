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

/-- Prime counts and logarithm checkpoints from `804259396` through `804676126`. -/
def gs2339 : List (ℕ × ℕ × ℕ) := [(23233, 20505461291, 20505461296), (24218, 0, 0), (24013, 0, 0),
  (23561, 0, 0), (23869, 0, 0), (24218, 0, 0), (23952, 0, 0), (24915, 0, 0), (24443, 0, 0), (24752,
  0, 0), (24361, 0, 0), (24362, 0, 0), (24628, 0, 0), (25449, 0, 0), (25530, 0, 0), (25531, 0, 0),
  (25695, 0, 0)]

theorem chunk2339 : resEqT (outerT3 2 1 1 10 804259396 804225910593391018 804228335328717166
  20505432388 20505432425 gs2339)
    804676126 804645661788069154 804648087148010174 20505950407 20505950444 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
