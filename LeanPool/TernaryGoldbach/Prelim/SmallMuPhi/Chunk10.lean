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

theorem w_60 : walkS 60000 6340485974806064888 1000 = some 6348829067407334979 := by decide +kernel

theorem w_61 : walkS 61000 6348829067407334979 1000 = some 6357005936277029289 := by decide +kernel

theorem w_62 : walkS 62000 6357005936277029289 1000 = some 6365057853254757333 := by decide +kernel

theorem w_63 : walkS 63000 6365057853254757333 1000 = some 6372977338632451915 := by decide +kernel

theorem w_64 : walkS 64000 6372977338632451915 1000 = some 6380735462685738051 := by decide +kernel

theorem w_65 : walkS 65000 6380735462685738051 1000 = some 6388393663559164492 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
