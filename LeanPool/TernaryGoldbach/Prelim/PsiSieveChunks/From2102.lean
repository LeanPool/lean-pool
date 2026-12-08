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

/-- Prime counts and logarithm checkpoints from `707102068` through `707517750`. -/
def gs2102 : List (ℕ × ℕ × ℕ) := [(22694, 20376717673, 20376717678), (22224, 0, 0), (23476, 0, 0),
  (23148, 0, 0), (22988, 0, 0), (22000, 0, 0), (22908, 0, 0), (22874, 0, 0), (23338, 0, 0), (23520,
  0, 0), (23232, 0, 0), (23448, 0, 0), (23082, 0, 0), (23072, 0, 0), (23550, 0, 0), (23740, 0, 0),
  (23154, 0, 0), (23234, 0, 0)]

theorem chunk2102 : resEqT (outerT3 2 1 1 10 707102068 707079114455886631 707081406594376078
  20376685562 20376685599 gs2102)
    707517750 707494865629395308 707497158434537740 20377273255 20377273294 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
