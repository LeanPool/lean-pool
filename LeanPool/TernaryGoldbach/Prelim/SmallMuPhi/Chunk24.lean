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

theorem w_144 : walkS 144000 6778382565504218659 1000 = some 6781827103346562807 := by
  decide +kernel

theorem w_145 : walkS 145000 6781827103346562807 1000 = some 6785282442498161141 := by
  decide +kernel

theorem w_146 : walkS 146000 6785282442498161141 1000 = some 6788694386611773813 := by
  decide +kernel

theorem w_147 : walkS 147000 6788694386611773813 1000 = some 6792127848307623369 := by
  decide +kernel

theorem w_148 : walkS 148000 6792127848307623369 1000 = some 6795472087827430446 := by
  decide +kernel

theorem w_149 : walkS 149000 6795472087827430446 1000 = some 6798779173123473292 := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
