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

/-- Prime counts and logarithm checkpoints from `678264318` through `678686353`. -/
def gs2032 : List (ℕ × ℕ × ℕ) := [(24382, 20335083564, 20335083569), (23773, 0, 0), (23549, 0, 0),
  (23203, 0, 0), (23224, 0, 0), (22939, 0, 0), (23000, 0, 0), (23163, 0, 0), (23264, 0, 0), (23285,
  0, 0), (22736, 0, 0), (22715, 0, 0), (23184, 0, 0), (23142, 0, 0), (24221, 0, 0), (24240, 0, 0),
  (23936, 0, 0), (24079, 0, 0)]

theorem chunk2032 : resEqT (outerT3 2 1 1 10 678264318 678236613904176400 678238858897916287
  20335047597 20335047637 gs2032)
    678686353 678657921524787915 678660167235219338 20335669633 20335669677 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
