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

/-- Prime counts and logarithm checkpoints from `674181288` through `674584926`. -/
def gs2022 : List (ℕ × ℕ × ℕ) := [(24168, 20329045451, 20329045456), (24826, 0, 0), (25760, 0, 0),
  (25564, 0, 0), (25454, 0, 0), (25018, 0, 0), (24732, 0, 0), (25442, 0, 0), (25906, 0, 0), (26270,
  0, 0), (26010, 0, 0), (25830, 0, 0), (25234, 0, 0), (24978, 0, 0), (24086, 0, 0), (24360, 0, 0)]

theorem chunk2022 : resEqT (outerT3 2 1 1 10 674181288 674158296058039522 674160533895138801
  20329009584 20329009628 gs2022)
    674584926 674560917690023684 674563156268865001 20329608115 20329608156 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
