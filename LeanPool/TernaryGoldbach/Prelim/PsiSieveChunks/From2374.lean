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

/-- Prime counts and logarithm checkpoints from `818729388` through `819149950`. -/
def gs2374 : List (ℕ × ℕ × ℕ) := [(25540, 20523295361, 20523295366), (25598, 0, 0), (24952, 0, 0),
  (24990, 0, 0), (24468, 0, 0), (23912, 0, 0), (23932, 0, 0), (24530, 0, 0), (24666, 0, 0), (24822,
  0, 0), (24070, 0, 0), (24768, 0, 0), (24404, 0, 0), (24700, 0, 0), (25028, 0, 0), (25194, 0, 0),
  (24988, 0, 0)]

theorem chunk2374 : resEqT (outerT3 2 1 1 10 818729388 818704613298827174 818707060700599624
  20523264153 20523264188 gs2374)
    819149950 819125365683881863 819127813705529653 20523777694 20523777731 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
