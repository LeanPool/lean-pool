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

theorem w_84 : walkS 84000 6508819310397126214 1000 = some 6514767353155126609 := by decide +kernel

theorem w_85 : walkS 85000 6514767353155126609 1000 = some 6520532005328876337 := by decide +kernel

theorem w_86 : walkS 86000 6520532005328876337 1000 = some 6526337122000886657 := by decide +kernel

theorem w_87 : walkS 87000 6526337122000886657 1000 = some 6532056021152032188 := by decide +kernel

theorem w_88 : walkS 88000 6532056021152032188 1000 = some 6537753991917232659 := by decide +kernel

theorem w_89 : walkS 89000 6537753991917232659 1000 = some 6543300288098367874 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
