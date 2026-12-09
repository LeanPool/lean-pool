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

/-- Prime counts and logarithm checkpoints from `698853178` through `699271722`. -/
def gs2082 : List (ℕ × ℕ × ℕ) := [(25142, 20364987205, 20364987210), (25020, 0, 0), (25278, 0, 0),
  (26094, 0, 0), (25288, 0, 0), (25206, 0, 0), (24660, 0, 0), (24746, 0, 0), (24420, 0, 0), (23940,
  0, 0), (24018, 0, 0), (23892, 0, 0), (24084, 0, 0), (24262, 0, 0), (24234, 0, 0), (24146, 0, 0),
  (24114, 0, 0)]

theorem chunk2082 : resEqT (outerT3 2 1 1 10 698853178 698829118862375974 698831397376527744
  20364951213 20364951254 gs2082)
    699271722 699247970620512477 699250249859864123 20365549932 20365549975 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
