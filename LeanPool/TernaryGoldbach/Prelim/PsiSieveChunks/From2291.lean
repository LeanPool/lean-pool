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

/-- Prime counts and logarithm checkpoints from `784499347` through `784904471`. -/
def gs2291 : List (ℕ × ℕ × ℕ) := [(17450, 20480578538, 20480578543), (16917, 0, 0), (16959, 0, 0),
  (16385, 0, 0), (16672, 0, 0), (17122, 0, 0), (16610, 0, 0), (16693, 0, 0), (17470, 0, 0), (17614,
  0, 0), (17410, 0, 0), (17614, 0, 0), (17716, 0, 0), (17574, 0, 0), (17450, 0, 0), (17696, 0, 0),
  (18290, 0, 0), (18270, 0, 0), (18822, 0, 0), (18413, 0, 0), (18864, 0, 0), (18679, 0, 0), (18434,
  0, 0)]

theorem chunk2291 : resEqT (outerT3 2 1 1 10 784499347 784460779281584415 784463174797811642
  20480556280 20480556314 gs2291)
    784904471 784867569010258593 784869964973438229 20481072557 20481072595 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
