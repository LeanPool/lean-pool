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

/-- Prime counts and logarithm checkpoints from `803441325` through `803851472`. -/
def gs2337 : List (ℕ × ℕ × ℕ) := [(24011, 20504444598, 20504444603), (24360, 0, 0), (24545, 0, 0),
  (24462, 0, 0), (23766, 0, 0), (24196, 0, 0), (24217, 0, 0), (24688, 0, 0), (23561, 0, 0), (23581,
  0, 0), (23746, 0, 0), (24032, 0, 0), (24135, 0, 0), (24688, 0, 0), (24320, 0, 0), (23889, 0, 0),
  (23950, 0, 0)]

theorem chunk2337 : resEqT (outerT3 2 1 1 10 803441325 803408646420711714 803411069995063817
  20504414698 20504414735 gs2337)
    803851472 803818513961334967 803820938136195777 20504925057 20504925090 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
