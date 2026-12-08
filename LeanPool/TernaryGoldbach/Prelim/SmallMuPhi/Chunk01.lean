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

theorem w_6 : walkS 6000 5189281828313639202 1000 = some 5265744141781868910 := by decide +kernel

theorem w_7 : walkS 7000 5265744141781868910 1000 = some 5333265472548250985 := by decide +kernel

theorem w_8 : walkS 8000 5333265472548250985 1000 = some 5392238033382364349 := by decide +kernel

theorem w_9 : walkS 9000 5392238033382364349 1000 = some 5445041050478589276 := by decide +kernel

theorem w_10 : walkS 10000 5445041050478589276 1000 = some 5492539020344018444 := by decide +kernel

theorem w_11 : walkS 11000 5492539020344018444 1000 = some 5535683387219304391 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
