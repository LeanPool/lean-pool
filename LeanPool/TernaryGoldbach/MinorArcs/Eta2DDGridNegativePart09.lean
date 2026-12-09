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

theorem gridB_negative_LLRL : chk 16 (-1) (-3 / 4) (-5 / 8) 0 (2 / 25) = true := by
  decide +kernel

theorem gridB_negative_RLL : chk 17 (-1) 0 (1 / 4) 0 (2 / 25) = true := by
  decide +kernel

theorem gridB_negative_RLRRRRR : chk 13 (-1) (7 / 16) (1 / 2) (3 / 50) (2 / 25) = true := by
  decide +kernel

end TernaryGoldbach.MinorArcs
