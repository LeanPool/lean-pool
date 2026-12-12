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

/-- Prime counts and logarithm checkpoints from `731435652` through `731856354`. -/
def gs2161 : List (ℕ × ℕ × ℕ) := [(26453, 20410555970, 20410555975), (26167, 0, 0), (26943, 0, 0),
  (26412, 0, 0), (25474, 0, 0), (24534, 0, 0), (24474, 0, 0), (23718, 0, 0), (23698, 0, 0), (23718,
  0, 0), (23698, 0, 0), (23677, 0, 0), (24065, 0, 0), (23739, 0, 0), (24637, 0, 0), (24637, 0, 0),
  (24658, 0, 0)]

theorem chunk2161 : resEqT (outerT3 2 1 1 10 731435652 731408015186572299 731410347509760285
  20410519787 20410519828 gs2161)
    731856354 731827191615562859 731829524634968704 20411094795 20411094836 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
