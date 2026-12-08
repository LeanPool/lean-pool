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

/-- Prime counts and logarithm checkpoints from `214149199` through `214515772`. -/
def gs889 : List (ℕ × ℕ × ℕ) := [(9668, 19182228664, 19182228669), (9841, 0, 0), (9707, 0, 0),
  (9477, 0, 0), (9476, 0, 0), (9592, 0, 0), (9880, 0, 0), (9956, 0, 0), (9726, 0, 0), (9803, 0, 0),
  (9669, 0, 0), (9554, 0, 0), (9515, 0, 0), (8959, 0, 0), (9132, 0, 0), (9476, 0, 0), (9746, 0, 0),
  (9400, 0, 0), (9055, 0, 0), (8576, 0, 0), (9036, 0, 0), (8959, 0, 0), (8997, 0, 0), (8921, 0, 0),
  (8940, 0, 0), (8710, 0, 0), (8671, 0, 0), (8441, 0, 0), (8269, 0, 0), (8710, 0, 0), (8806, 0, 0),
  (8940, 0, 0), (8844, 0, 0), (8806, 0, 0), (8269, 0, 0), (8191, 0, 0), (8423, 0, 0), (9324, 0, 0),
  (9937, 0, 0), (9171, 0, 0)]

theorem chunk889 : resEqT (outerT3 2 1 1 10 214149199 214129599840889543 214130892233305812
  19182183460 19182183581 gs889)
    214515772 214495381626859739 214496674837702833 19183893764 19183893879 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
