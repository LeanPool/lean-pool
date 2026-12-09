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

theorem w_78 : walkS 78000 6471841139871762510 1000 = some 6478156356896934691 := by decide +kernel

theorem w_79 : walkS 79000 6478156356896934691 1000 = some 6484417592571512157 := by decide +kernel

theorem w_80 : walkS 80000 6484417592571512157 1000 = some 6490603861401649041 := by decide +kernel

theorem w_81 : walkS 81000 6490603861401649041 1000 = some 6496712110764215543 := by decide +kernel

theorem w_82 : walkS 82000 6496712110764215543 1000 = some 6502824663412353262 := by decide +kernel

theorem w_83 : walkS 83000 6502824663412353262 1000 = some 6508819310397126214 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
