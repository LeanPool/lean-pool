/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Checker

/-!
# Kernel replay of a segment of the fixed-point certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMuPhi

theorem w_108 : walkS 108000 6634567152388323521 1000 = some 6639192575806384998 := by
  decide +kernel

theorem w_109 : walkS 109000 6639192575806384998 1000 = some 6643745631151585649 := by
  decide +kernel

theorem w_110 : walkS 110000 6643745631151585649 1000 = some 6648232954118903762 := by
  decide +kernel

theorem w_111 : walkS 111000 6648232954118903762 1000 = some 6652738693332884054 := by
  decide +kernel

theorem w_112 : walkS 112000 6652738693332884054 1000 = some 6657145696182332173 := by
  decide +kernel

theorem w_113 : walkS 113000 6657145696182332173 1000 = some 6661586584718710094 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
