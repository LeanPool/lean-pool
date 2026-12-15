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

/-- Prime counts and logarithm checkpoints from `738892238` through `739295300`. -/
def gs2179 : List (ℕ × ℕ × ℕ) := [(22729, 20420693405, 20420693410), (22892, 0, 0), (22729, 0, 0),
  (23036, 0, 0), (22831, 0, 0), (23015, 0, 0), (23036, 0, 0), (22259, 0, 0), (21954, 0, 0), (21973,
  0, 0), (21872, 0, 0), (21647, 0, 0), (21810, 0, 0), (22138, 0, 0), (22076, 0, 0), (22035, 0, 0),
  (22259, 0, 0), (22771, 0, 0)]

theorem chunk2179 : resEqT (outerT3 2 1 1 10 738892238 738860602324011445 738862946077270226
  20420662629 20420662666 gs2179)
    739295300 739263180347284757 739265524698441325 20421207975 20421208013 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
