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

theorem gridB_negative_LRLRR : chk 15 (-1) (-3 / 8) (-1 / 4) (1 / 25) (2 / 25) = true := by
  decide +kernel

theorem gridB_negative_RLRRRRL : chk 13 (-1) (7 / 16) (1 / 2) (1 / 25) (3 / 50) = true := by
  decide +kernel

theorem gridB_negative_RRLLRRL : chk 13 (-1) (9 / 16) (5 / 8) (1 / 25) (3 / 50) = true := by
  decide +kernel

end TernaryGoldbach.MinorArcs
