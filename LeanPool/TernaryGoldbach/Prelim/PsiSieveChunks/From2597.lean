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

/-- Prime counts and logarithm checkpoints from `910573159` through `910992453`. -/
def gs2597 : List (ℕ × ℕ × ℕ) := [(21951, 20629608908, 20629608913), (21331, 0, 0), (21868, 0, 0),
  (21435, 0, 0), (21332, 0, 0), (21249, 0, 0), (21724, 0, 0), (22033, 0, 0), (22508, 0, 0), (21992,
  0, 0), (22570, 0, 0), (22590, 0, 0), (22281, 0, 0), (22508, 0, 0), (22570, 0, 0), (22137, 0, 0),
  (22013, 0, 0), (22425, 0, 0), (22777, 0, 0)]

theorem chunk2597 : resEqT (outerT3 2 1 1 10 910573159 910534758728985256 910537330092417955
  20629584788 20629584823 gs2597)
    910992453 910955256011028613 910957827868919076 20630045154 20630045189 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
