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

theorem gridB_negative_LLRRL : chk 15 (-1) (-5 / 8) (-1 / 2) 0 (1 / 25) = true := by
  decide +kernel

theorem gridB_negative_RLRLL : chk 15 (-1) (1 / 4) (3 / 8) 0 (1 / 25) = true := by
  decide +kernel

theorem gridB_negative_RRLRRL : chk 14 (-1) (5 / 8) (11 / 16) (1 / 25) (2 / 25) = true := by
  decide +kernel

theorem gridB_negative_RRLRRR : chk 14 (-1) (11 / 16) (3 / 4) (1 / 25) (2 / 25) = true := by
  decide +kernel

end TernaryGoldbach.MinorArcs
