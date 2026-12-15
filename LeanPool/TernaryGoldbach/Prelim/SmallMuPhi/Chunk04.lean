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

theorem w_24 : walkS 24000 5882656775069292781 1000 = some 5903016526692635321 := by decide +kernel

theorem w_25 : walkS 25000 5903016526692635321 1000 = some 5922836062194439568 := by decide +kernel

theorem w_26 : walkS 26000 5922836062194439568 1000 = some 5941456254532505240 := by decide +kernel

theorem w_27 : walkS 27000 5941456254532505240 1000 = some 5959558567650452718 := by decide +kernel

theorem w_28 : walkS 28000 5959558567650452718 1000 = some 5977145970120794001 := by decide +kernel

theorem w_29 : walkS 29000 5977145970120794001 1000 = some 5994232938706865460 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
