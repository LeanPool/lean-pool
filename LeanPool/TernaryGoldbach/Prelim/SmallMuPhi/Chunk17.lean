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

theorem w_102 : walkS 102000 6605989527056240475 1000 = some 6610837732568966564 := by
  decide +kernel

theorem w_103 : walkS 103000 6610837732568966564 1000 = some 6615601895072018913 := by
  decide +kernel

theorem w_104 : walkS 104000 6615601895072018913 1000 = some 6620441721485812363 := by
  decide +kernel

theorem w_105 : walkS 105000 6620441721485812363 1000 = some 6625179854929626329 := by
  decide +kernel

theorem w_106 : walkS 106000 6625179854929626329 1000 = some 6629897803982890150 := by
  decide +kernel

theorem w_107 : walkS 107000 6629897803982890150 1000 = some 6634567152388323521 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
