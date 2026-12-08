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

/-- Prime counts and logarithm checkpoints from `700942018` through `701359480`. -/
def gs2087 : List (ℕ × ℕ × ℕ) := [(25604, 20367972253, 20367972258), (25290, 0, 0), (25234, 0, 0),
  (25230, 0, 0), (24090, 0, 0), (24822, 0, 0), (25272, 0, 0), (24822, 0, 0), (24906, 0, 0), (24914,
  0, 0), (24798, 0, 0), (24402, 0, 0), (23970, 0, 0), (23818, 0, 0), (23490, 0, 0), (23436, 0, 0),
  (23364, 0, 0)]

theorem chunk2087 : resEqT (outerT3 2 1 1 10 700942018 700916575702448520 700918857862837101
  20367935708 20367935748 gs2087)
    701359480 701336466475447738 701338749358820181 20368531105 20368531146 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
