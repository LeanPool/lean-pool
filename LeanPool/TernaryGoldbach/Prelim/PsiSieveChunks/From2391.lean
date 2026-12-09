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

/-- Prime counts and logarithm checkpoints from `825803808` through `826205535`. -/
def gs2391 : List (ℕ × ℕ × ℕ) := [(27492, 20531901071, 20531901076), (28858, 0, 0), (28628, 0, 0),
  (29016, 0, 0), (28740, 0, 0), (28708, 0, 0), (28118, 0, 0), (29040, 0, 0), (28842, 0, 0), (28726,
  0, 0), (28700, 0, 0), (29130, 0, 0), (28757, 0, 0), (28972, 0, 0)]

theorem chunk2391 : resEqT (outerT3 2 1 1 10 825803808 825776397363810227 825778855858152861
  20531867764 20531867802 gs2391)
    826205535 826176465208736059 826178924380398455 20532354117 20532354150 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
