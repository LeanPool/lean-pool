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

/-- Prime counts and logarithm checkpoints from `373866225` through `374163482`. -/
def gs1286 : List (ℕ × ℕ × ℕ) := [(8074, 19739430197, 19739430202), (8133, 0, 0), (7837, 0, 0),
  (7501, 0, 0), (7245, 0, 0), (7620, 0, 0), (7541, 0, 0), (7679, 0, 0), (7521, 0, 0), (7422, 0, 0),
  (7344, 0, 0), (7205, 0, 0), (7146, 0, 0), (6811, 0, 0), (6870, 0, 0), (6929, 0, 0), (6850, 0, 0),
  (6870, 0, 0), (7067, 0, 0), (6929, 0, 0), (7106, 0, 0), (6929, 0, 0), (6851, 0, 0), (7008, 0, 0),
  (7225, 0, 0), (7363, 0, 0), (7659, 0, 0), (7699, 0, 0), (7561, 0, 0), (7107, 0, 0), (7048, 0, 0),
  (7106, 0, 0), (7443, 0, 0), (7403, 0, 0), (7817, 0, 0), (7620, 0, 0), (8094, 0, 0), (8232, 0, 0),
  (8745, 0, 0), (8647, 0, 0)]

theorem chunk1286 : resEqT (outerT3 2 1 1 10 373866225 373835628111506357 373837317631379973
  19739408569 19739408640 gs1286)
    374163482 374133718812916802 374135408634575655 19740203348 19740203407 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
