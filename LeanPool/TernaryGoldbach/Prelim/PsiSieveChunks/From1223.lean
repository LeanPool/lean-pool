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

/-- Prime counts and logarithm checkpoints from `348672026` through `349076643`. -/
def gs1223 : List (ℕ × ℕ × ℕ) := [(12215, 19669677315, 19669677320), (12707, 0, 0), (12727, 0, 0),
  (13062, 0, 0), (13258, 0, 0), (13219, 0, 0), (13533, 0, 0), (13455, 0, 0), (13258, 0, 0), (13121,
  0, 0), (12904, 0, 0), (12826, 0, 0), (12373, 0, 0), (12039, 0, 0), (11606, 0, 0), (11901, 0, 0),
  (11999, 0, 0), (12157, 0, 0), (11822, 0, 0), (11567, 0, 0), (11429, 0, 0), (11429, 0, 0), (11843,
  0, 0), (11743, 0, 0), (11843, 0, 0), (11645, 0, 0), (11430, 0, 0), (11645, 0, 0), (11685, 0, 0),
  (12137, 0, 0), (12059, 0, 0), (11921, 0, 0), (12059, 0, 0)]

theorem chunk1223 : resEqT (outerT3 2 1 1 10 348672026 348646896173873310 348648538072357634
  19669642247 19669642322 gs1223)
    349076643 349051079522398855 349052722145786605 19670802025 19670802102 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
