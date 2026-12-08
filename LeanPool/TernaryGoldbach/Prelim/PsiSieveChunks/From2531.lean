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

/-- Prime counts and logarithm checkpoints from `883693898` through `884112211`. -/
def gs2531 : List (ℕ × ℕ × ℕ) := [(22619, 20599646885, 20599646890), (23443, 0, 0), (23031, 0, 0),
  (22763, 0, 0), (22743, 0, 0), (22949, 0, 0), (22970, 0, 0), (23669, 0, 0), (23876, 0, 0), (23691,
  0, 0), (23423, 0, 0), (23176, 0, 0), (23299, 0, 0), (23114, 0, 0), (23114, 0, 0), (23505, 0, 0),
  (23341, 0, 0), (23587, 0, 0)]

theorem chunk2531 : resEqT (outerT3 2 1 1 10 883693898 883657063178649260 883659609382743850
  20599621274 20599621307 gs2531)
    884112211 884076764417089527 884079311157282296 20600094534 20600094565 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
