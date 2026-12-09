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

/-- Prime counts and logarithm checkpoints from `718203516` through `718624284`. -/
def gs2129 : List (ℕ × ℕ × ℕ) := [(26392, 20392300279, 20392300284), (27284, 0, 0), (26667, 0, 0),
  (25919, 0, 0), (26246, 0, 0), (26552, 0, 0), (26104, 0, 0), (26502, 0, 0), (27350, 0, 0), (26619,
  0, 0), (26695, 0, 0), (26471, 0, 0), (25696, 0, 0), (25512, 0, 0), (25533, 0, 0), (25226, 0, 0)]

theorem chunk2129 : resEqT (outerT3 2 1 1 10 718203516 718177075555954888 718179385766152431
  20392263517 20392263555 gs2129)
    718624284 718596488890817535 718598799854534800 20392849205 20392849244 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
