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

/-- Prime counts and logarithm checkpoints from `982516718` through `982939151`. -/
def gs2771 : List (ℕ × ℕ × ℕ) := [(22280, 20705650591, 20705650596), (22218, 0, 0), (22176, 0, 0),
  (22570, 0, 0), (23067, 0, 0), (21804, 0, 0), (22073, 0, 0), (21866, 0, 0), (21700, 0, 0), (21908,
  0, 0), (21783, 0, 0), (21369, 0, 0), (21286, 0, 0), (21991, 0, 0), (22528, 0, 0), (22446, 0, 0),
  (22301, 0, 0), (23254, 0, 0), (23813, 0, 0)]

theorem chunk2771 : resEqT (outerT3 2 1 1 10 982516718 982476308163351780 982478971816754362
  20705627900 20705627934 gs2771)
    982939151 982900197961588122 982902862078811256 20706057761 20706057789 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
