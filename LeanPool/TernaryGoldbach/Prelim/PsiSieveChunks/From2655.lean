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

/-- Prime counts and logarithm checkpoints from `934610365` through `935023578`. -/
def gs2655 : List (ℕ × ℕ × ℕ) := [(24147, 20655666112, 20655666117), (24168, 0, 0), (24395, 0, 0),
  (23921, 0, 0), (24002, 0, 0), (24210, 0, 0), (24188, 0, 0), (24086, 0, 0), (24891, 0, 0), (24106,
  0, 0), (25201, 0, 0), (24540, 0, 0), (24643, 0, 0), (25057, 0, 0), (24478, 0, 0), (23652, 0, 0),
  (23528, 0, 0)]

theorem chunk2655 : resEqT (outerT3 2 1 1 10 934610365 934573370150799765 934575974828024154
  20655640263 20655640295 gs2655)
    935023578 934986032679073082 934988637876222518 20656082287 20656082320 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
