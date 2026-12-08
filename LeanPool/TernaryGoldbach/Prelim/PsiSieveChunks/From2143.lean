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

/-- Prime counts and logarithm checkpoints from `724011030` through `724429996`. -/
def gs2143 : List (ℕ × ℕ × ℕ) := [(23110, 20400349101, 20400349106), (23022, 0, 0), (23360, 0, 0),
  (23268, 0, 0), (23758, 0, 0), (23852, 0, 0), (23896, 0, 0), (23916, 0, 0), (23460, 0, 0), (22440,
  0, 0), (23204, 0, 0), (22434, 0, 0), (22782, 0, 0), (22906, 0, 0), (23594, 0, 0), (23544, 0, 0),
  (23220, 0, 0), (23200, 0, 0)]

theorem chunk2143 : resEqT (outerT3 2 1 1 10 724011030 723988444779721247 723990765042372597
  20400317167 20400317206 gs2143)
    724429996 724407146502297550 724409467425140596 20400895671 20400895710 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
