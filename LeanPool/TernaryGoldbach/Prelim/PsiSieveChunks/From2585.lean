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

/-- Prime counts and logarithm checkpoints from `905686389` through `906088867`. -/
def gs2585 : List (ℕ × ℕ × ℕ) := [(12973, 20624217976, 20624217981), (13076, 0, 0), (12623, 0, 0),
  (12498, 0, 0), (13283, 0, 0), (13179, 0, 0), (12829, 0, 0), (13509, 0, 0), (13922, 0, 0), (13881,
  0, 0), (13798, 0, 0), (13468, 0, 0), (13200, 0, 0), (13468, 0, 0), (13118, 0, 0), (12932, 0, 0),
  (12828, 0, 0), (13159, 0, 0), (13984, 0, 0), (13613, 0, 0), (13468, 0, 0), (13530, 0, 0), (13613,
  0, 0), (12973, 0, 0), (13324, 0, 0), (14025, 0, 0), (13943, 0, 0), (13963, 0, 0), (14335, 0, 0),
  (13963, 0, 0)]

theorem chunk2585 : resEqT (outerT3 2 1 1 10 905686389 905639173234604554 905641740138132515
  20624203634 20624203680 gs2585)
    906088867 906042628107714072 906045195301650374 20624647925 20624647969 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
