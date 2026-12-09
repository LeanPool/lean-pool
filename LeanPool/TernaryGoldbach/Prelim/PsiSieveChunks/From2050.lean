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

/-- Prime counts and logarithm checkpoints from `685665591` through `686082622`. -/
def gs2050 : List (ℕ × ℕ × ℕ) := [(22198, 20345932962, 20345932967), (22789, 0, 0), (22890, 0, 0),
  (22768, 0, 0), (22727, 0, 0), (22768, 0, 0), (22483, 0, 0), (23053, 0, 0), (23643, 0, 0), (23623,
  0, 0), (23135, 0, 0), (23175, 0, 0), (23887, 0, 0), (24254, 0, 0), (23460, 0, 0), (22972, 0, 0),
  (23562, 0, 0), (23644, 0, 0)]

theorem chunk2050 : resEqT (outerT3 2 1 1 10 685665591 685635419322177019 685637675772192352
  20345900572 20345900613 gs2050)
    686082622 686053533466269240 686055790611095039 20346508600 20346508640 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
