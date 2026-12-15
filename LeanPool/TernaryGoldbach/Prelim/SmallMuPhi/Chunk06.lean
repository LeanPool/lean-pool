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

theorem w_36 : walkS 36000 6085112080338549379 1000 = some 6098752067671157773 := by decide +kernel

theorem w_37 : walkS 37000 6098752067671157773 1000 = some 6112024217455047803 := by decide +kernel

theorem w_38 : walkS 38000 6112024217455047803 1000 = some 6125020528886857110 := by decide +kernel

theorem w_39 : walkS 39000 6125020528886857110 1000 = some 6137687800269161755 := by decide +kernel

theorem w_40 : walkS 40000 6137687800269161755 1000 = some 6150084269582216558 := by decide +kernel

theorem w_41 : walkS 41000 6150084269582216558 1000 = some 6162185786677230815 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
