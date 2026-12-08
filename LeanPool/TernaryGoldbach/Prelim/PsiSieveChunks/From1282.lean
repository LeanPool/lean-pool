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

/-- Prime counts and logarithm checkpoints from `372516934` through `372849566`. -/
def gs1282 : List (ℕ × ℕ × ℕ) := [(9040, 19735817320, 19735817325), (9000, 0, 0), (8664, 0, 0),
  (8961, 0, 0), (8842, 0, 0), (8388, 0, 0), (8586, 0, 0), (8467, 0, 0), (8783, 0, 0), (8941, 0, 0),
  (8447, 0, 0), (8408, 0, 0), (7895, 0, 0), (8290, 0, 0), (8447, 0, 0), (8211, 0, 0), (8151, 0, 0),
  (8428, 0, 0), (8507, 0, 0), (8566, 0, 0), (8072, 0, 0), (8665, 0, 0), (8388, 0, 0), (8250, 0, 0),
  (8172, 0, 0), (7816, 0, 0), (7678, 0, 0), (7855, 0, 0), (7974, 0, 0), (7954, 0, 0), (8231, 0, 0),
  (8408, 0, 0), (7855, 0, 0), (7955, 0, 0), (8033, 0, 0), (8132, 0, 0), (8151, 0, 0), (8172, 0, 0),
  (8013, 0, 0), (7836, 0, 0)]

theorem chunk1282 : resEqT (outerT3 2 1 1 10 372516934 372487373033610128 372489060995684843
  19735793020 19735793092 gs1282)
    372849566 372818408786444644 372820097123898001 19736685553 19736685620 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
