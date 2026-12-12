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

/-- Prime counts and logarithm checkpoints from `740550523` through `740962105`. -/
def gs2183 : List (ℕ × ℕ × ℕ) := [(24978, 20422938143, 20422938148), (25265, 0, 0), (24957, 0, 0),
  (25203, 0, 0), (25183, 0, 0), (25346, 0, 0), (25570, 0, 0), (25898, 0, 0), (25713, 0, 0), (25877,
  0, 0), (26123, 0, 0), (26387, 0, 0), (26307, 0, 0), (26388, 0, 0), (26265, 0, 0), (26122, 0, 0)]

theorem chunk2183 : resEqT (outerT3 2 1 1 10 740550523 740521075858734142 740523422223082746
  20422904399 20422904439 gs2183)
    740962105 740933766745162571 740936113811897167 20423460022 20423460061 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
