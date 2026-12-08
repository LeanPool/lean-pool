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

theorem w_48 : walkS 48000 6229183066675562833 1000 = some 6239478978853675699 := by decide +kernel

theorem w_49 : walkS 49000 6239478978853675699 1000 = some 6249512832373330015 := by decide +kernel

theorem w_50 : walkS 50000 6249512832373330015 1000 = some 6259478677510107524 := by decide +kernel

theorem w_51 : walkS 51000 6259478677510107524 1000 = some 6269156441836850239 := by decide +kernel

theorem w_52 : walkS 52000 6269156441836850239 1000 = some 6278672018359388781 := by decide +kernel

theorem w_53 : walkS 53000 6278672018359388781 1000 = some 6288012920199803430 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
