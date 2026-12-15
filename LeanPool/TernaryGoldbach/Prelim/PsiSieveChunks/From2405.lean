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

/-- Prime counts and logarithm checkpoints from `831650694` through `832067324`. -/
def gs2405 : List (ℕ × ℕ × ℕ) := [(28530, 20538957374, 20538957379), (28303, 0, 0), (28078, 0, 0),
  (27831, 0, 0), (27441, 0, 0), (27811, 0, 0), (27257, 0, 0), (27708, 0, 0), (27338, 0, 0), (27544,
  0, 0), (27483, 0, 0), (27873, 0, 0), (27564, 0, 0), (27298, 0, 0), (28571, 0, 0)]

theorem chunk2405 : resEqT (outerT3 2 1 1 10 831650694 831621547503978571 831624015708944840
  20538923055 20538923089 gs2405)
    832067324 832038163778927847 832040632661654271 20539423896 20539423932 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
