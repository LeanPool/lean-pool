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

/-- Prime counts and logarithm checkpoints from `958804487` through `959229606`. -/
def gs2714 : List (ℕ × ℕ × ℕ) := [(25025, 20681223838, 20681223843), (24156, 0, 0), (24364, 0, 0),
  (24611, 0, 0), (24674, 0, 0), (23908, 0, 0), (23867, 0, 0), (24053, 0, 0), (23950, 0, 0), (25708,
  0, 0), (25004, 0, 0), (25233, 0, 0), (25563, 0, 0), (25976, 0, 0), (26722, 0, 0), (26059, 0, 0),
  (26246, 0, 0)]

theorem chunk2714 : resEqT (outerT3 2 1 1 10 958804487 958767583165609124 958770214491080316
  20681197725 20681197758 gs2714)
    959229606 959193413329237950 959196045192514156 20681641011 20681641044 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
