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

/-- Prime counts and logarithm checkpoints from `719854822` through `720258939`. -/
def gs2133 : List (ℕ × ℕ × ℕ) := [(26256, 20394596584, 20394596589), (27771, 0, 0), (26167, 0, 0),
  (25658, 0, 0), (25698, 0, 0), (25433, 0, 0), (25026, 0, 0), (24862, 0, 0), (24189, 0, 0), (24087,
  0, 0), (24495, 0, 0), (25128, 0, 0), (25168, 0, 0), (24638, 0, 0), (24679, 0, 0), (24862, 0, 0)]

theorem chunk2133 : resEqT (outerT3 2 1 1 10 719854822 719828532700437503 719830845866152352
  20394560094 20394560135 gs2133)
    720258939 720230208767339187 720232522624837648 20395121325 20395121361 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
