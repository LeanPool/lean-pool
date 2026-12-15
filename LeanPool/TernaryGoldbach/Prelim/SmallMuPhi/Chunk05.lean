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

theorem w_30 : walkS 30000 5994232938706865460 1000 = some 6010579634112590458 := by decide +kernel

theorem w_31 : walkS 31000 6010579634112590458 1000 = some 6026239888406583395 := by decide +kernel

theorem w_32 : walkS 32000 6026239888406583395 1000 = some 6041532789035198747 := by decide +kernel

theorem w_33 : walkS 33000 6041532789035198747 1000 = some 6056626555382961449 := by decide +kernel

theorem w_34 : walkS 34000 6056626555382961449 1000 = some 6071089891007726376 := by decide +kernel

theorem w_35 : walkS 35000 6071089891007726376 1000 = some 6085112080338549379 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
