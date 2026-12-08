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

/-- Prime counts and logarithm checkpoints from `807146146` through `807565332`. -/
def gs2346 : List (ℕ × ℕ × ℕ) := [(26174, 20509047733, 20509047738), (25138, 0, 0), (24380, 0, 0),
  (24508, 0, 0), (24242, 0, 0), (24688, 0, 0), (23982, 0, 0), (23894, 0, 0), (24136, 0, 0), (24440,
  0, 0), (24492, 0, 0), (24288, 0, 0), (24882, 0, 0), (24130, 0, 0), (25206, 0, 0), (24930, 0, 0),
  (25676, 0, 0)]

theorem chunk2346 : resEqT (outerT3 2 1 1 10 807146146 807120871931203157 807123301322517050
  20509015290 20509015326 gs2346)
    807565332 807540060663654025 807542490679820504 20509534499 20509534535 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
