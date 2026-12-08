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

/-- Prime counts and logarithm checkpoints from `880399800` through `880815937`. -/
def gs2523 : List (ℕ × ℕ × ℕ) := [(24036, 20595913979, 20595913984), (23748, 0, 0), (23707, 0, 0),
  (25004, 0, 0), (24572, 0, 0), (23212, 0, 0), (22780, 0, 0), (22389, 0, 0), (22677, 0, 0), (22615,
  0, 0), (22760, 0, 0), (23254, 0, 0), (23150, 0, 0), (23234, 0, 0), (22677, 0, 0), (22615, 0, 0),
  (22060, 0, 0), (21647, 0, 0)]

theorem chunk2523 : resEqT (outerT3 2 1 1 10 880399800 880364493478830379 880367035495935005
  20595886663 20595886697 gs2523)
    880815937 880778166338565920 880780708883944193 20596359221 20596359256 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
