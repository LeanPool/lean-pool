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

/-- Prime counts and logarithm checkpoints from `997861408` through `998267902`. -/
def gs2808 : List (ℕ × ℕ × ℕ) := [(31194, 20721156213, 20721156218), (31250, 0, 0), (30330, 0, 0),
  (31098, 0, 0), (30546, 0, 0), (31222, 0, 0), (31668, 0, 0), (31460, 0, 0), (31782, 0, 0), (31874,
  0, 0), (31664, 0, 0), (31356, 0, 0), (31050, 0, 0)]

theorem chunk2808 : resEqT (outerT3 2 1 1 10 997861408 997830370413783593 997833055254219083
  20721124939 20721124969 gs2808)
    998267902 998237316279199386 998240001735280081 20721532223 20721532251 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
