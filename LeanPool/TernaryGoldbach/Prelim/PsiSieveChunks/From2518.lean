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

/-- Prime counts and logarithm checkpoints from `878341849` through `878747703`. -/
def gs2518 : List (ℕ × ℕ × ℕ) := [(23560, 20593573246, 20593573251), (24013, 0, 0), (24342, 0, 0),
  (23539, 0, 0), (23787, 0, 0), (23766, 0, 0), (23107, 0, 0), (23621, 0, 0), (23663, 0, 0), (23849,
  0, 0), (24075, 0, 0), (24569, 0, 0), (24281, 0, 0), (24322, 0, 0), (24178, 0, 0), (23952, 0, 0),
  (23230, 0, 0)]

theorem chunk2518 : resEqT (outerT3 2 1 1 10 878341849 878306135528452556 878308674652363803
  20593546407 20593546441 gs2518)
    878747703 878713253651893264 878715793313432046 20594008370 20594008406 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
