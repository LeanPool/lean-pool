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

/-- Prime counts and logarithm checkpoints from `893508652` through `893915771`. -/
def gs2555 : List (ℕ × ℕ × ℕ) := [(21106, 20610690194, 20610690199), (20632, 0, 0), (20322, 0, 0),
  (20674, 0, 0), (20425, 0, 0), (20014, 0, 0), (20694, 0, 0), (19973, 0, 0), (19766, 0, 0), (20818,
  0, 0), (20714, 0, 0), (20282, 0, 0), (20674, 0, 0), (20405, 0, 0), (20282, 0, 0), (20220, 0, 0),
  (20220, 0, 0), (20220, 0, 0), (19746, 0, 0), (19932, 0, 0)]

theorem chunk2555 : resEqT (outerT3 2 1 1 10 893508652 893469974796817637 893472531695200951
  20610666558 20610666592 gs2555)
    893915771 893876071029684858 893878628377262197 20611122095 20611122130 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
