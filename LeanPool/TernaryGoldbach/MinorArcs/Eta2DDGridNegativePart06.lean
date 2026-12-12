/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDExpand

/-!
# Negative-sign grid for the second-derivative estimate

Kernel checks for a collection of subrectangles of the negative-sign case.
-/

@[expose] public section

namespace TernaryGoldbach.MinorArcs

theorem gridB_negative_LRLLRR : chk 14 (-1) (-7 / 16) (-3 / 8) (1 / 25) (2 / 25) = true := by
  decide +kernel

theorem gridB_negative_RRLLRLL : chk 13 (-1) (1 / 2) (9 / 16) (1 / 25) (3 / 50) = true := by
  decide +kernel

theorem gridB_negative_RRR : chk 17 (-1) (3 / 4) 1 0 (2 / 25) = true := by
  decide +kernel

end TernaryGoldbach.MinorArcs
