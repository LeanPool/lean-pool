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

/-- Prime counts and logarithm checkpoints from `691852000` through `692254236`. -/
def gs2065 : List (ℕ × ℕ × ℕ) := [(21458, 20354913630, 20354913635), (22192, 0, 0), (22398, 0, 0),
  (22932, 0, 0), (22908, 0, 0), (23034, 0, 0), (23160, 0, 0), (23024, 0, 0), (22756, 0, 0), (23288,
  0, 0), (22522, 0, 0), (21950, 0, 0), (21876, 0, 0), (21862, 0, 0), (21930, 0, 0), (21710, 0, 0),
  (21600, 0, 0), (21636, 0, 0)]

theorem chunk2065 : resEqT (outerT3 2 1 1 10 691852000 691830624257078291 691832891386638092
  20354882596 20354882637 gs2065)
    692254236 692232943956287977 692235211724865281 20355463819 20355463858 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
