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

/-- Prime counts and logarithm checkpoints from `777139786` through `777550600`. -/
def gs2273 : List (ℕ × ℕ × ℕ) := [(13553, 20471148234, 20471148239), (14125, 0, 0), (13778, 0, 0),
  (13696, 0, 0), (13532, 0, 0), (13265, 0, 0), (13451, 0, 0), (13327, 0, 0), (13266, 0, 0), (13225,
  0, 0), (13245, 0, 0), (13450, 0, 0), (13921, 0, 0), (13860, 0, 0), (13695, 0, 0), (13778, 0, 0),
  (13839, 0, 0), (14617, 0, 0), (14740, 0, 0), (14843, 0, 0), (14903, 0, 0), (14577, 0, 0), (14555,
  0, 0), (14638, 0, 0), (15416, 0, 0), (14904, 0, 0), (15272, 0, 0), (15579, 0, 0), (15764, 0, 0)]

theorem chunk2273 : resEqT (outerT3 2 1 1 10 777139786 777097584881527460 777099973385506734
  20471130773 20471130820 gs2273)
    777550600 777510226613490161 777512615486256882 20471659260 20471659302 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
