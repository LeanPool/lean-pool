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

theorem w_120 : walkS 120000 6687206554484702760 1000 = some 6691341463704370266 := by
  decide +kernel

theorem w_121 : walkS 121000 6691341463704370266 1000 = some 6695414452891015997 := by
  decide +kernel

theorem w_122 : walkS 122000 6695414452891015997 1000 = some 6699486504654875044 := by
  decide +kernel

theorem w_123 : walkS 123000 6699486504654875044 1000 = some 6703566135293605854 := by
  decide +kernel

theorem w_124 : walkS 124000 6703566135293605854 1000 = some 6707609846256649616 := by
  decide +kernel

theorem w_125 : walkS 125000 6707609846256649616 1000 = some 6711552151962069658 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
