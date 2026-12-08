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

/-- Prime counts and logarithm checkpoints from `888188217` through `888606221`. -/
def gs2542 : List (ℕ × ℕ × ℕ) := [(22727, 20604719820, 20604719825), (22584, 0, 0), (22645, 0, 0),
  (22460, 0, 0), (22295, 0, 0), (22295, 0, 0), (21780, 0, 0), (21760, 0, 0), (21677, 0, 0), (21801,
  0, 0), (22254, 0, 0), (21739, 0, 0), (22233, 0, 0), (21842, 0, 0), (21657, 0, 0), (21368, 0, 0),
  (20997, 0, 0), (21883, 0, 0), (22007, 0, 0)]

theorem chunk2542 : resEqT (outerT3 2 1 1 10 888188217 888151339798886868 888153891148693614
  20604694217 20604694252 gs2542)
    888606221 888568012434962303 888570564286070106 20605164732 20605164765 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
