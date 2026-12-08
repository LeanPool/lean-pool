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

/-- Prime counts and logarithm checkpoints from `691449826` through `691852000`. -/
def gs2064 : List (ℕ × ℕ × ℕ) := [(19832, 20354329827, 20354329832), (19444, 0, 0), (19856, 0, 0),
  (19624, 0, 0), (19884, 0, 0), (19692, 0, 0), (20394, 0, 0), (20030, 0, 0), (19804, 0, 0), (19364,
  0, 0), (19020, 0, 0), (19540, 0, 0), (20118, 0, 0), (20144, 0, 0), (19918, 0, 0), (20808, 0, 0),
  (20804, 0, 0), (20724, 0, 0), (21450, 0, 0), (21724, 0, 0)]

theorem chunk2064 : resEqT (outerT3 2 1 1 10 691449826 691429496632719537 691431763188475783
  20354301128 20354301170 gs2064)
    691852000 691830624257078291 691832891386638092 20354882596 20354882637 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
