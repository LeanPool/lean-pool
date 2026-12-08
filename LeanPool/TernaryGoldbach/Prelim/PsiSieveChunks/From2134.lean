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

/-- Prime counts and logarithm checkpoints from `720258939` through `720662736`. -/
def gs2134 : List (ℕ × ℕ × ℕ) := [(24945, 20395155973, 20395155978), (24475, 0, 0), (23985, 0, 0),
  (23986, 0, 0), (24434, 0, 0), (24475, 0, 0), (24618, 0, 0), (25373, 0, 0), (26168, 0, 0), (26617,
  0, 0), (26213, 0, 0), (26250, 0, 0), (26590, 0, 0), (25578, 0, 0), (25242, 0, 0), (24848, 0, 0)]

theorem chunk2134 : resEqT (outerT3 2 1 1 10 720258939 720230208767339187 720232522624837648
  20395121325 20395121361 gs2134)
    720662736 720638238843938910 720640553403583106 20395681794 20395681834 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
