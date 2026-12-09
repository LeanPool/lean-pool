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

/-- Prime counts and logarithm checkpoints from `997431023` through `997861408`. -/
def gs2807 : List (ℕ × ℕ × ℕ) := [(30315, 20720723945, 20720723950), (30253, 0, 0), (30150, 0, 0),
  (29983, 0, 0), (30813, 0, 0), (31248, 0, 0), (30772, 0, 0), (30813, 0, 0), (30626, 0, 0), (30585,
  0, 0), (30834, 0, 0), (30937, 0, 0), (31559, 0, 0), (31497, 0, 0)]

theorem chunk2807 : resEqT (outerT3 2 1 1 10 997431023 997398174001375839 997400858198593337
  20720693538 20720693567 gs2807)
    997861408 997830370413783593 997833055254219083 20721124939 20721124969 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
