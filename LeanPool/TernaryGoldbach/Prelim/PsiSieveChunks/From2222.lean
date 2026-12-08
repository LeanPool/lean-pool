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

/-- Prime counts and logarithm checkpoints from `756560624` through `756965767`. -/
def gs2222 : List (ℕ × ℕ × ℕ) := [(20670, 20444320544, 20444320549), (21160, 0, 0), (21999, 0, 0),
  (22306, 0, 0), (22081, 0, 0), (22060, 0, 0), (21876, 0, 0), (21590, 0, 0), (21366, 0, 0), (21161,
  0, 0), (20772, 0, 0), (21079, 0, 0), (20629, 0, 0), (20548, 0, 0), (20895, 0, 0), (21611, 0, 0),
  (21406, 0, 0), (21080, 0, 0), (20854, 0, 0)]

theorem chunk2222 : resEqT (outerT3 2 1 1 10 756560624 756526283041949628 756528651303374424
  20444293206 20444293245 gs2222)
    756965767 756930982823611144 756933351643463609 20444828572 20444828607 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
