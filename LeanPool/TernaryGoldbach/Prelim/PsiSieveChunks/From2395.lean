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

/-- Prime counts and logarithm checkpoints from `827479252` through `827905856`. -/
def gs2395 : List (ℕ × ℕ × ℕ) := [(27836, 20533928228, 20533928233), (28434, 0, 0), (29128, 0, 0),
  (28809, 0, 0), (28899, 0, 0), (28614, 0, 0), (28878, 0, 0), (28598, 0, 0), (27874, 0, 0), (27914,
  0, 0), (28594, 0, 0), (29316, 0, 0), (28635, 0, 0), (28030, 0, 0), (27045, 0, 0)]

theorem chunk2395 : resEqT (outerT3 2 1 1 10 827479252 827451365820162247 827453827118845909
  20533894576 20533894610 gs2395)
    827905856 827874964471189427 827877426479366813 20534409987 20534410023 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
