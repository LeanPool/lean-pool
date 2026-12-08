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

theorem w_0 : walkS 0 0 1000 = some 4290506541316088690 := by decide +kernel

theorem w_1 : walkS 1000 4290506541316088690 1000 = some 4639608775027046773 := by decide +kernel

theorem w_2 : walkS 2000 4639608775027046773 1000 = some 4841401367758095653 := by decide +kernel

theorem w_3 : walkS 3000 4841401367758095653 1000 = some 4987016589152311447 := by decide +kernel

theorem w_4 : walkS 4000 4987016589152311447 1000 = some 5098301051803967027 := by decide +kernel

theorem w_5 : walkS 5000 5098301051803967027 1000 = some 5189281828313639202 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
