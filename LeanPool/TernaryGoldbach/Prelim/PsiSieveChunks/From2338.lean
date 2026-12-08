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

/-- Prime counts and logarithm checkpoints from `803851472` through `804259396`. -/
def gs2338 : List (ℕ × ℕ × ℕ) := [(23746, 20504954611, 20504954616), (23110, 0, 0), (22618, 0, 0),
  (22412, 0, 0), (23131, 0, 0), (22413, 0, 0), (22002, 0, 0), (23090, 0, 0), (22577, 0, 0), (22638,
  0, 0), (21839, 0, 0), (22126, 0, 0), (22475, 0, 0), (22515, 0, 0), (22536, 0, 0), (22618, 0, 0),
  (22926, 0, 0), (23152, 0, 0)]

theorem chunk2338 : resEqT (outerT3 2 1 1 10 803851472 803818513961334967 803820938136195777
  20504925057 20504925090 gs2338)
    804259396 804225910593391018 804228335328717166 20505432388 20505432425 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
