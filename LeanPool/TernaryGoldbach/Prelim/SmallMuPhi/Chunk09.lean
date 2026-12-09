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

theorem w_54 : walkS 54000 6288012920199803430 1000 = some 6297168401211892141 := by decide +kernel

theorem w_55 : walkS 55000 6297168401211892141 1000 = some 6306143018676849473 := by decide +kernel

theorem w_56 : walkS 56000 6306143018676849473 1000 = some 6314932087822780987 := by decide +kernel

theorem w_57 : walkS 57000 6314932087822780987 1000 = some 6323709056464560750 := by decide +kernel

theorem w_58 : walkS 58000 6323709056464560750 1000 = some 6332037750828486859 := by decide +kernel

theorem w_59 : walkS 59000 6332037750828486859 1000 = some 6340485974806064888 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
