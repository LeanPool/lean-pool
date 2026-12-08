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

/-- Prime counts and logarithm checkpoints from `690201208` through `690614892`. -/
def gs2061 : List (ℕ × ℕ × ℕ) := [(23372, 20352527578, 20352527583), (23902, 0, 0), (24326, 0, 0),
  (24580, 0, 0), (24168, 0, 0), (23522, 0, 0), (23332, 0, 0), (22772, 0, 0), (22974, 0, 0), (22210,
  0, 0), (22296, 0, 0), (22148, 0, 0), (22672, 0, 0), (22070, 0, 0), (22174, 0, 0), (22304, 0, 0),
  (22546, 0, 0), (22316, 0, 0)]

theorem chunk2061 : resEqT (outerT3 2 1 1 10 690201208 690178598127556772 690180862728745491
  20352493699 20352493741 gs2061)
    690614892 690592919613525967 690595184893530239 20353092887 20353092927 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
