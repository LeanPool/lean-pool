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

/-- Prime counts and logarithm checkpoints from `889428247` through `889836472`. -/
def gs2545 : List (ℕ × ℕ × ℕ) := [(20628, 20606112585, 20606112590), (20606, 0, 0), (20051, 0, 0),
  (20916, 0, 0), (20792, 0, 0), (19762, 0, 0), (19185, 0, 0), (19226, 0, 0), (19289, 0, 0), (19226,
  0, 0), (18443, 0, 0), (19185, 0, 0), (19000, 0, 0), (19144, 0, 0), (19103, 0, 0), (19144, 0, 0),
  (18979, 0, 0), (18402, 0, 0), (18897, 0, 0), (19309, 0, 0), (18938, 0, 0)]

theorem chunk2545 : resEqT (outerT3 2 1 1 10 889428247 889389228586305853 889391781408129865
  20606089380 20606089410 gs2545)
    889836472 889795852869247445 889798406123067362 20606548248 20606548282 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
