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

/-- Prime counts and logarithm checkpoints from `833724712` through `834137260`. -/
def gs2410 : List (ℕ × ℕ × ℕ) := [(26594, 20541445719, 20541445724), (27070, 0, 0), (26664, 0, 0),
  (26466, 0, 0), (27056, 0, 0), (27450, 0, 0), (28314, 0, 0), (28264, 0, 0), (28056, 0, 0), (27624,
  0, 0), (27512, 0, 0), (27858, 0, 0), (28108, 0, 0), (27752, 0, 0), (27760, 0, 0)]

theorem chunk2410 : resEqT (outerT3 2 1 1 10 833724712 833698650033571019 833701121646090426
  20541413806 20541413840 gs2410)
    834137260 834109914310625275 834112386584097188 20541908510 20541908545 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
