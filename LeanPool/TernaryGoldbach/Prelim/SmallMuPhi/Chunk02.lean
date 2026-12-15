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

theorem w_12 : walkS 12000 5535683387219304391 1000 = some 5575622090668539691 := by decide +kernel

theorem w_13 : walkS 13000 5575622090668539691 1000 = some 5612948604051624264 := by decide +kernel

theorem w_14 : walkS 14000 5612948604051624264 1000 = some 5647438175875884944 := by decide +kernel

theorem w_15 : walkS 15000 5647438175875884944 1000 = some 5679672119114485244 := by decide +kernel

theorem w_16 : walkS 16000 5679672119114485244 1000 = some 5710216096653661175 := by decide +kernel

theorem w_17 : walkS 17000 5710216096653661175 1000 = some 5738592982690245403 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
