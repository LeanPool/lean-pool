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

/-- Prime counts and logarithm checkpoints from `762682329` through `763101152`. -/
def gs2237 : List (ℕ × ℕ × ℕ) := [(19860, 20452378195, 20452378200), (19532, 0, 0), (19799, 0, 0),
  (20965, 0, 0), (20269, 0, 0), (20616, 0, 0), (20863, 0, 0), (21271, 0, 0), (21537, 0, 0), (21435,
  0, 0), (21558, 0, 0), (21415, 0, 0), (21721, 0, 0), (21374, 0, 0), (20740, 0, 0), (21456, 0, 0),
  (21006, 0, 0), (21128, 0, 0), (21067, 0, 0), (21211, 0, 0)]

theorem chunk2237 : resEqT (outerT3 2 1 1 10 762682329 762646955854754473 762649331090311211
  20452352141 20452352175 gs2237)
    763101152 763066868435585531 763069244235486281 20452901132 20452901172 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
