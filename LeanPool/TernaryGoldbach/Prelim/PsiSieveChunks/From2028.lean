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

/-- Prime counts and logarithm checkpoints from `676640215` through `677047194`. -/
def gs2028 : List (ℕ × ℕ × ℕ) := [(24644, 20332686667, 20332686672), (24116, 0, 0), (23607, 0, 0),
  (24542, 0, 0), (23709, 0, 0), (24157, 0, 0), (23831, 0, 0), (24197, 0, 0), (23770, 0, 0), (24542,
  0, 0), (24360, 0, 0), (23771, 0, 0), (24278, 0, 0), (23648, 0, 0), (23344, 0, 0), (23343, 0, 0),
  (23120, 0, 0)]

theorem chunk2028 : resEqT (outerT3 2 1 1 10 676640215 676612835135526056 676615077462900268
  20332650227 20332650268 gs2028)
    677047194 677018233157020480 677020476190164054 20333251518 20333251560 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
