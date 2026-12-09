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

/-- Prime counts and logarithm checkpoints from `742223232` through `742624696`. -/
def gs2187 : List (ℕ × ℕ × ℕ) := [(24484, 20425193592, 20425193597), (23886, 0, 0), (23534, 0, 0),
  (24460, 0, 0), (22944, 0, 0), (23522, 0, 0), (23790, 0, 0), (23314, 0, 0), (23334, 0, 0), (22752,
  0, 0), (23850, 0, 0), (23210, 0, 0), (23350, 0, 0), (23298, 0, 0), (23658, 0, 0), (24210, 0, 0),
  (23868, 0, 0)]

theorem chunk2187 : resEqT (outerT3 2 1 1 10 742223232 742199337613890780 742201686792242167
  20425160587 20425160627 gs2187)
    742624696 742601187218803501 742603537023407265 20425701336 20425701373 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
