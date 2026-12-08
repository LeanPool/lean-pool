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

/-- Prime counts and logarithm checkpoints from `860196205` through `860606504`. -/
def gs2474 : List (ℕ × ℕ × ℕ) := [(28577, 20572704285, 20572704290), (28535, 0, 0), (28001, 0, 0),
  (27157, 0, 0), (26560, 0, 0), (26149, 0, 0), (26025, 0, 0), (26252, 0, 0), (27116, 0, 0), (27610,
  0, 0), (27054, 0, 0), (27734, 0, 0), (27630, 0, 0), (28145, 0, 0), (27754, 0, 0)]

theorem chunk2474 : resEqT (outerT3 2 1 1 10 860196205 860166124168104338 860168635532651383
  20572671049 20572671082 gs2474)
    860606504 860575216172423025 860577728169888335 20573147921 20573147952 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
