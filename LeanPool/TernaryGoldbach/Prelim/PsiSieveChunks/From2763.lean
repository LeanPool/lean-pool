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

/-- Prime counts and logarithm checkpoints from `979226967` through `979636723`. -/
def gs2763 : List (ℕ × ℕ × ℕ) := [(24016, 20702298532, 20702298537), (24098, 0, 0), (24409, 0, 0),
  (23974, 0, 0), (24864, 0, 0), (24678, 0, 0), (24637, 0, 0), (24140, 0, 0), (23767, 0, 0), (23622,
  0, 0), (23519, 0, 0), (24098, 0, 0), (24720, 0, 0), (23684, 0, 0), (24285, 0, 0), (23664, 0, 0),
  (23581, 0, 0)]

theorem chunk2763 : resEqT (outerT3 2 1 1 10 979226967 979188398049562970 979191058092492597
  20702273995 20702274023 gs2763)
    979636723 979597002704770443 979599663233819318 20702692355 20702692383 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
