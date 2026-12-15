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

/-- Prime counts and logarithm checkpoints from `931722193` through `932137823`. -/
def gs2648 : List (ℕ × ℕ × ℕ) := [(21975, 20652568835, 20652568840), (21583, 0, 0), (22409, 0, 0),
  (22739, 0, 0), (22450, 0, 0), (22946, 0, 0), (22925, 0, 0), (22677, 0, 0), (22471, 0, 0), (22017,
  0, 0), (21727, 0, 0), (21686, 0, 0), (22038, 0, 0), (21954, 0, 0), (21356, 0, 0), (21253, 0, 0),
  (20529, 0, 0), (20613, 0, 0), (20282, 0, 0)]

theorem chunk2648 : resEqT (outerT3 2 1 1 10 931722193 931683120516622768 931685721822912296
  20652545237 20652545267 gs2648)
    932137823 932097538717943286 932100140496187163 20652991224 20652991260 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
