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

theorem w_114 : walkS 114000 6661586584718710094 1000 = some 6665970046730170624 := by
  decide +kernel

theorem w_115 : walkS 115000 6665970046730170624 1000 = some 6670248047441342741 := by
  decide +kernel

theorem w_116 : walkS 116000 6670248047441342741 1000 = some 6674541235583940925 := by
  decide +kernel

theorem w_117 : walkS 117000 6674541235583940925 1000 = some 6678820064222002188 := by
  decide +kernel

theorem w_118 : walkS 118000 6678820064222002188 1000 = some 6683018893906618267 := by
  decide +kernel

theorem w_119 : walkS 119000 6683018893906618267 1000 = some 6687206554484702760 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
