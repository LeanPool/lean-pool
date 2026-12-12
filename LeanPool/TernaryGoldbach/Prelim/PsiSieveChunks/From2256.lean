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

/-- Prime counts and logarithm checkpoints from `770223595` through `770636030`. -/
def gs2256 : List (ℕ × ℕ × ℕ) := [(15613, 20462211682, 20462211687), (15532, 0, 0), (15797, 0, 0),
  (15266, 0, 0), (15244, 0, 0), (14857, 0, 0), (14999, 0, 0), (15572, 0, 0), (15921, 0, 0), (16145,
  0, 0), (15368, 0, 0), (14938, 0, 0), (14652, 0, 0), (14467, 0, 0), (14897, 0, 0), (14570, 0, 0),
  (14038, 0, 0), (14631, 0, 0), (15532, 0, 0), (15368, 0, 0), (15327, 0, 0), (16043, 0, 0), (16002,
  0, 0), (15082, 0, 0), (15368, 0, 0), (15593, 0, 0), (15613, 0, 0)]

theorem chunk2256 : resEqT (outerT3 2 1 1 10 770223595 770183703115185633 770186084638778741
  20462191393 20462191435 gs2256)
    770636030 770596901369519448 770599283294286613 20462726724 20462726767 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
