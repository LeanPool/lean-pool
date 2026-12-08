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

/-- Prime counts and logarithm checkpoints from `756145555` through `756560624`. -/
def gs2221 : List (ℕ × ℕ × ℕ) := [(21876, 20443773377, 20443773382), (21998, 0, 0), (22346, 0, 0),
  (21794, 0, 0), (21589, 0, 0), (21242, 0, 0), (21406, 0, 0), (21998, 0, 0), (22224, 0, 0), (22162,
  0, 0), (21508, 0, 0), (21589, 0, 0), (21692, 0, 0), (22244, 0, 0), (22326, 0, 0), (22039, 0, 0),
  (21897, 0, 0), (21876, 0, 0), (21263, 0, 0)]

theorem chunk2221 : resEqT (outerT3 2 1 1 10 756145555 756112435075399751 756114802751602679
  20443744428 20443744466 gs2221)
    756560624 756526283041949628 756528651303374424 20444293206 20444293245 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
