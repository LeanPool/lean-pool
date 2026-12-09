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

/-- Prime counts and logarithm checkpoints from `843633586` through `844035496`. -/
def gs2434 : List (ℕ × ℕ × ℕ) := [(20382, 20553252975, 20553252980), (20054, 0, 0), (21138, 0, 0),
  (20746, 0, 0), (20790, 0, 0), (20762, 0, 0), (21258, 0, 0), (20446, 0, 0), (20498, 0, 0), (20890,
  0, 0), (20988, 0, 0), (21372, 0, 0), (21558, 0, 0), (21722, 0, 0), (21162, 0, 0), (21558, 0, 0),
  (22140, 0, 0), (22200, 0, 0), (22246, 0, 0)]

theorem chunk2434 : resEqT (outerT3 2 1 1 10 843633586 843613615515458667 843616102224009461
  20553228804 20553228833 gs2434)
    844035496 844013667948152056 844016155145315985 20553705089 20553705125 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
