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

/-- Prime counts and logarithm checkpoints from `777550600` through `777959213`. -/
def gs2274 : List (ℕ × ℕ × ℕ) := [(15395, 20471679077, 20471679082), (15232, 0, 0), (15600, 0, 0),
  (14924, 0, 0), (14884, 0, 0), (15231, 0, 0), (15846, 0, 0), (16419, 0, 0), (16685, 0, 0), (15743,
  0, 0), (15785, 0, 0), (16337, 0, 0), (15702, 0, 0), (16378, 0, 0), (16051, 0, 0), (16091, 0, 0),
  (15723, 0, 0), (15416, 0, 0), (15273, 0, 0), (15293, 0, 0), (16256, 0, 0), (16091, 0, 0), (15846,
  0, 0), (15621, 0, 0), (15068, 0, 0), (15723, 0, 0)]

theorem chunk2274 : resEqT (outerT3 2 1 1 10 777550600 777510226613490161 777512615486256882
  20471659260 20471659302 gs2274)
    777959213 777918886910494901 777921276187299351 20472184634 20472184677 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
