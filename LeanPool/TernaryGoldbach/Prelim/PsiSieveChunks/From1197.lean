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

/-- Prime counts and logarithm checkpoints from `338041769` through `338444827`. -/
def gs1197 : List (ℕ × ℕ × ℕ) := [(11312, 19638713483, 19638713488), (11195, 0, 0), (11195, 0, 0),
  (11332, 0, 0), (11430, 0, 0), (11666, 0, 0), (12177, 0, 0), (11686, 0, 0), (12118, 0, 0), (11882,
  0, 0), (11411, 0, 0), (11823, 0, 0), (11765, 0, 0), (12118, 0, 0), (11528, 0, 0), (11156, 0, 0),
  (10861, 0, 0), (11175, 0, 0), (11470, 0, 0), (11333, 0, 0), (11234, 0, 0), (11706, 0, 0), (11470,
  0, 0), (11941, 0, 0), (11156, 0, 0), (11117, 0, 0), (11431, 0, 0), (11313, 0, 0), (11430, 0, 0),
  (11530, 0, 0), (11646, 0, 0), (11608, 0, 0), (11608, 0, 0), (11529, 0, 0), (11706, 0, 0)]

theorem chunk1197 : resEqT (outerT3 2 1 1 10 338041769 338016310088112464 338017928135004571
  19638679983 19638680062 gs1197)
    338444827 338419661183896161 338421279931096192 19639871605 19639871681 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
