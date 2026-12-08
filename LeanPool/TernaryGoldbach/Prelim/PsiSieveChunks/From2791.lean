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

/-- Prime counts and logarithm checkpoints from `990819872` through `991221223`. -/
def gs2791 : List (ℕ × ℕ × ℕ) := [(28317, 20714071888, 20714071893), (27426, 0, 0), (28276, 0, 0),
  (28669, 0, 0), (28711, 0, 0), (28006, 0, 0), (28276, 0, 0), (28317, 0, 0), (28960, 0, 0), (28690,
  0, 0), (29374, 0, 0), (28711, 0, 0), (29394, 0, 0), (30224, 0, 0)]

theorem chunk2791 : resEqT (outerT3 2 1 1 10 990819872 990785235020222471 990787909808054851
  20714043298 20714043327 gs2791)
    991221223 991188043969111192 991190719320017834 20714448284 20714448314 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
