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

theorem w_138 : walkS 138000 6757093904261128892 1000 = some 6760747087559032429 := by
  decide +kernel

theorem w_139 : walkS 139000 6760747087559032429 1000 = some 6764289375758062501 := by
  decide +kernel

theorem w_140 : walkS 140000 6764289375758062501 1000 = some 6767876150983055743 := by
  decide +kernel

theorem w_141 : walkS 141000 6767876150983055743 1000 = some 6771405179907296656 := by
  decide +kernel

theorem w_142 : walkS 142000 6771405179907296656 1000 = some 6774933504372483218 := by
  decide +kernel

theorem w_143 : walkS 143000 6774933504372483218 1000 = some 6778382565504218659 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
