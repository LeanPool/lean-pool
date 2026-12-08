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

/-- Prime counts and logarithm checkpoints from `686082622` through `686491241`. -/
def gs2051 : List (ℕ × ℕ × ℕ) := [(23297, 20346542572, 20346542577), (23664, 0, 0), (23379, 0, 0),
  (23400, 0, 0), (22768, 0, 0), (23502, 0, 0), (23949, 0, 0), (24579, 0, 0), (24987, 0, 0), (24722,
  0, 0), (24906, 0, 0), (25333, 0, 0), (24458, 0, 0), (23827, 0, 0), (23949, 0, 0), (24010, 0, 0),
  (23889, 0, 0)]

theorem chunk2051 : resEqT (outerT3 2 1 1 10 686082622 686053533466269240 686055790611095039
  20346508600 20346508640 gs2051)
    686491241 686462748069246378 686465005919318798 20347104005 20347104043 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
