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

/-- Prime counts and logarithm checkpoints from `689792946` through `690201208`. -/
def gs2060 : List (ℕ × ℕ × ℕ) := [(24144, 20351937031, 20351937036), (24130, 0, 0), (24210, 0, 0),
  (23966, 0, 0), (24262, 0, 0), (24504, 0, 0), (24948, 0, 0), (25070, 0, 0), (24546, 0, 0), (24604,
  0, 0), (24072, 0, 0), (23376, 0, 0), (23450, 0, 0), (23424, 0, 0), (23430, 0, 0), (23170, 0, 0),
  (22956, 0, 0)]

theorem chunk2060 : resEqT (outerT3 2 1 1 10 689792946 689769112242003001 689771376142086187
  20351902013 20351902053 gs2060)
    690201208 690178598127556772 690180862728745491 20352493699 20352493741 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
