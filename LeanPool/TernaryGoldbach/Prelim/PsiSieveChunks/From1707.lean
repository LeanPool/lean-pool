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

/-- Prime counts and logarithm checkpoints from `545003228` through `545409038`. -/
def gs1707 : List (ℕ × ℕ × ℕ) := [(10742, 20116321983, 20116321988), (10582, 0, 0), (10622, 0, 0),
  (10722, 0, 0), (10662, 0, 0), (11366, 0, 0), (11105, 0, 0), (11427, 0, 0), (11266, 0, 0), (11326,
  0, 0), (11064, 0, 0), (11729, 0, 0), (11567, 0, 0), (11467, 0, 0), (11809, 0, 0), (11608, 0, 0),
  (11648, 0, 0), (11587, 0, 0), (11709, 0, 0), (11688, 0, 0), (11226, 0, 0), (11265, 0, 0), (11025,
  0, 0), (11366, 0, 0), (10924, 0, 0), (10683, 0, 0), (10984, 0, 0), (11246, 0, 0), (11507, 0, 0),
  (11528, 0, 0), (11467, 0, 0), (11225, 0, 0), (11488, 0, 0), (11567, 0, 0), (11266, 0, 0), (11347,
  0, 0)]

theorem chunk1707 : resEqT (outerT3 2 1 1 10 545003228 544967280070470709 544969299025733846
  20116302250 20116302303 gs1707)
    545409038 545373515973793160 545375535347452946 20117046572 20117046629 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
